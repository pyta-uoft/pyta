"""
Release tooling for the python-ta and python-ta-z3 packages.

Usage (from the repository root):

- Prepare a release by updating the release metadata in the working tree:
    uv run scripts/release.py prepare 2.14.0

- Prepare a release and open a pull request (requires clean working tree and GitHub CLI):
    uv run scripts/release.py prepare 2.14.0 --pr

- Check that the release metadata is consistent (run in CI):

    uv run scripts/release.py check
"""

from __future__ import annotations

import datetime
import re
import subprocess
from pathlib import Path
from typing import Optional

import click
import toml
from packaging.requirements import Requirement
from packaging.version import InvalidVersion, Version

ROOT = Path(__file__).resolve().parents[1]
PYTHON_TA_PYPROJECT = ROOT / "packages/python-ta/pyproject.toml"
PYTHON_TA_Z3_PYPROJECT = ROOT / "packages/python-ta-z3/pyproject.toml"
PYTHON_TA_CHANGELOG = ROOT / "packages/python-ta/CHANGELOG.md"
PYTHON_TA_Z3_CHANGELOG = ROOT / "packages/python-ta-z3/CHANGELOG.md"
CITATION = ROOT / "CITATION.cff"
PR_TEMPLATE = ROOT / ".github/PULL_REQUEST_TEMPLATE.md"

# The exact python-ta-z3 version pinned in python-ta's z3 extra
Z3_PIN_PATTERN = re.compile(r'("python-ta-z3\s*==\s*)([^"]+)(")')

UNRELEASED_HEADING = "## Unreleased"
UNRELEASED_TEMPLATE = """## Unreleased

### ✨ Enhancements

### 💫 New checkers

### 🐛 Bug fixes

### 🔧 Internal changes

"""


class ReleaseError(click.ClickException):
    """Raised when the release metadata is inconsistent or a release can't be prepared."""


def read_version(pyproject: Path) -> str:
    """Return the package version declared in the given pyproject.toml."""
    return toml.load(pyproject)["project"]["version"]


def read_z3_pin() -> Optional[str]:
    """Return the python-ta-z3 version pinned with == in python-ta's z3 extra, or None if
    python-ta-z3 isn't pinned to exactly one version.
    """
    z3_extra = toml.load(PYTHON_TA_PYPROJECT)["project"]["optional-dependencies"]["z3"]
    for requirement in map(Requirement, z3_extra):
        if requirement.name == "python-ta-z3":
            specifiers = list(requirement.specifier)
            if len(specifiers) == 1 and specifiers[0].operator == "==":
                return specifiers[0].version
    return None


def check() -> list[str]:
    """Return a list of problems with the release metadata (empty if there are none)."""
    problems = []
    python_ta_version = read_version(PYTHON_TA_PYPROJECT)
    python_ta_z3_version = read_version(PYTHON_TA_Z3_PYPROJECT)
    z3_pin = read_z3_pin()

    if python_ta_z3_version != python_ta_version:
        problems.append(
            f"python-ta-z3 version ({python_ta_z3_version}) does not match "
            f"python-ta version ({python_ta_version})"
        )
    if z3_pin is None:
        problems.append('python-ta\'s z3 extra does not pin "python-ta-z3 == <version>"')
    elif z3_pin != python_ta_z3_version:
        problems.append(
            f"python-ta's z3 extra pins python-ta-z3 == {z3_pin}, but the python-ta-z3 "
            f"version is {python_ta_z3_version}"
        )
    for changelog in (PYTHON_TA_CHANGELOG, PYTHON_TA_Z3_CHANGELOG):
        count = changelog.read_text(encoding="utf-8").splitlines().count(UNRELEASED_HEADING)
        if count != 1:
            problems.append(
                f'{changelog.relative_to(ROOT)} has {count} "{UNRELEASED_HEADING}" headings '
                "(expected 1)"
            )
    return problems


def release_changelog(text: str, version: str, date: str, name: str) -> tuple[str, bool]:
    """Return the changelog text with its Unreleased section released as the given version,
    and whether that section had any changes.

    Empty subsections are removed from the released section. A released section with no
    changes says "No changes.".
    """
    lines = text.splitlines(keepends=True)
    try:
        start = next(i for i, line in enumerate(lines) if line.rstrip() == UNRELEASED_HEADING)
    except StopIteration:
        raise ReleaseError(f'{name} has no "{UNRELEASED_HEADING}" section') from None
    end = next(
        (i for i in range(start + 1, len(lines)) if lines[i].startswith("## ")),
        len(lines),
    )

    # Split the Unreleased section into its preamble and subsections, keeping non-empty ones
    body = lines[start + 1 : end]
    subsections: list[list[str]] = [[]]
    for line in body:
        if line.startswith("### "):
            subsections.append([])
        subsections[-1].append(line)
    preamble, *subsections = subsections
    kept = [preamble] + [sub for sub in subsections if "".join(sub[1:]).strip()]
    has_changes = any("".join(sub).strip() for sub in kept)

    released_body = "".join("".join(sub).strip() + "\n\n" for sub in kept if "".join(sub).strip())
    if not has_changes:
        released_body = "No changes.\n\n"
    released = f"## [{version}] - {date}\n\n{released_body}"

    return (
        "".join(lines[:start]) + UNRELEASED_TEMPLATE + released + "".join(lines[end:]),
        has_changes,
    )


def validate_new_version(version: str) -> None:
    """Raise a ReleaseError if the given version can't be released."""
    try:
        new = Version(version)
    except InvalidVersion:
        new = None
    # Only allow final releases written in their normalized X.Y.Z form
    if new is None or version != new.base_version or len(new.release) != 3:
        raise ReleaseError(f"Version must have the form X.Y.Z, got {version!r}")

    current = read_version(PYTHON_TA_PYPROJECT)
    if new <= Version(current):
        raise ReleaseError(f"Version {version} is not newer than the current version {current}")

    if run(["git", "tag", "--list", f"v{version}"], capture=True).strip():
        raise ReleaseError(f"Tag v{version} already exists")


def prepare(version: str, date: str) -> None:
    """Update the release metadata in the working tree for releasing the given version.

    - Sets the version of both packages, and the exact python-ta-z3 version pinned in python-ta's
      z3 extra, to the new version.
    - In both changelogs, turns the "Unreleased" section into a section for the new version
      (removing empty subsections), and adds a new empty "Unreleased" section above it.
    - Sets the version and release date in CITATION.cff.
    - Runs `uv lock` to update uv.lock.
    """
    # Check that the current release metadata and the new version are valid
    problems = check()
    if problems:
        raise ReleaseError("Fix the release metadata first:\n  " + "\n  ".join(problems))
    validate_new_version(version)

    # Compute the released changelogs before writing any files, so that a changelog error
    # leaves the working tree unchanged
    changelogs = {}
    for changelog in (PYTHON_TA_CHANGELOG, PYTHON_TA_Z3_CHANGELOG):
        name = str(changelog.relative_to(ROOT))
        changelogs[changelog], has_changes = release_changelog(
            changelog.read_text(encoding="utf-8"), version, date, name
        )
        if changelog == PYTHON_TA_CHANGELOG and not has_changes:
            raise ReleaseError(f"{name} has no changes in its Unreleased section")

    # 1. Set the version of both packages, and the python-ta-z3 version pinned in python-ta's
    #    z3 extra
    for package in ("python-ta", "python-ta-z3"):
        run(["uv", "version", "--package", package, version, "--frozen"], capture=True)
    pyproject = PYTHON_TA_PYPROJECT.read_text(encoding="utf-8")
    write(PYTHON_TA_PYPROJECT, Z3_PIN_PATTERN.sub(rf"\g<1>{version}\g<3>", pyproject, count=1))

    # 2. Release the "Unreleased" section of both changelogs, and add a new empty one
    for changelog, text in changelogs.items():
        write(changelog, text)

    # 3. Set the version and release date in CITATION.cff
    citation = CITATION.read_text(encoding="utf-8")
    citation = re.sub(r"^version: .*$", f"version: {version}", citation, count=1, flags=re.M)
    citation = re.sub(
        r"^date-released: .*$", f'date-released: "{date}"', citation, count=1, flags=re.M
    )
    write(CITATION, citation)

    # 4. Update uv.lock with the new package versions
    run(["uv", "lock"])

    # Check that the updated release metadata is consistent
    problems = check()
    if problems:
        raise ReleaseError(
            "Release metadata is inconsistent after updating:\n  " + "\n  ".join(problems)
        )


def open_pull_request(version: str) -> None:
    """Commit the prepared release on a new branch, push it, and open a pull request."""
    files = [
        PYTHON_TA_PYPROJECT,
        PYTHON_TA_Z3_PYPROJECT,
        PYTHON_TA_CHANGELOG,
        PYTHON_TA_Z3_CHANGELOG,
        CITATION,
        ROOT / "uv.lock",
    ]
    branch = f"release-v{version}"
    title = f"Release v{version}!"
    run(["git", "add", *[str(f) for f in files]])
    run(["git", "commit", "-m", title])
    run(["git", "push", "-u", "origin", branch])
    run(["gh", "pr", "create", "--base", "master", "--title", title, "--body", pr_body(version)])


def pr_body(version: str) -> str:
    """Return the pull request description for releasing the given version, using the PR template."""
    template = PR_TEMPLATE.read_text(encoding="utf-8")
    description = (
        f"This PR is the release for v{version}. It was generated by "
        f"`uv run scripts/release.py prepare {version} --pr`, and:\n\n"
        f"- Sets the version of `python-ta` and `python-ta-z3` (and the `python-ta-z3` pin in "
        f"`python-ta`'s `z3` extra) to {version}\n"
        f"- Moves the Unreleased changelog entries of both packages into a {version} section\n"
        f"- Sets the version and release date in `CITATION.cff`\n"
        f"- Updates `uv.lock`\n\n"
    )
    # Add the description after the template's instructions for the Proposed Changes section
    body = template.replace("\n\n<details>", f"\n\n{description}<details>", 1)
    return body.replace(
        "- [ ] I have updated the project Changelog", "- [x] I have updated the project Changelog"
    )


def write(path: Path, text: str) -> None:
    """Write text to the given file, keeping LF line endings."""
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def run(args: list[str], capture: bool = False) -> str:
    """Run the given command from the repository root, raising a ReleaseError if it fails."""
    result = subprocess.run(args, cwd=ROOT, capture_output=capture, text=True)
    if result.returncode != 0:
        detail = f": {result.stderr.strip()}" if capture and result.stderr else ""
        raise ReleaseError(f"Command failed ({' '.join(args)}){detail}")
    return result.stdout if capture else ""


@click.group()
def main() -> None:
    """Release tooling for the python-ta and python-ta-z3 packages."""


@main.command("check")
def check_command() -> None:
    """Check that the release metadata is consistent."""
    problems = check()
    if problems:
        raise ReleaseError("\n".join(problems))
    click.echo("Release metadata is consistent.")


@main.command("prepare")
@click.argument("version")
@click.option(
    "--date",
    default=lambda: datetime.date.today().isoformat(),
    show_default="today",
    help="The release date for the changelogs and CITATION.cff.",
)
@click.option(
    "--pr",
    is_flag=True,
    help="Prepare the release on a new release-vX.Y.Z branch, then commit, push, and open a "
    "pull request.",
)
def prepare_command(version: str, date: str, pr: bool) -> None:
    """Prepare a release of VERSION, such as 2.14.0."""
    if pr:
        if run(["git", "status", "--porcelain", "--untracked-files=no"], capture=True).strip():
            raise ReleaseError("--pr requires a working tree with no uncommitted changes")
        validate_new_version(version)
        run(["git", "switch", "-c", f"release-v{version}"])
    prepare(version, date)
    if pr:
        open_pull_request(version)
    else:
        click.echo(f"Prepared release v{version}. Review the changes with `git diff`.")


if __name__ == "__main__":
    main()
