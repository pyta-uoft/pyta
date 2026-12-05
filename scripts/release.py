"""
Release tooling for the python-ta and python-ta-z3 packages.

Usage (from the repository root):

- Prepare a release by updating the release metadata in the working tree:
    python scripts/release.py prepare 2.14.0

- Prepare a release and open a pull request (requires clean working tree and GitHub CLI):
    python scripts/release.py prepare 2.14.0 --pr

- Check that the release metadata is consistent (run in CI):

    python scripts/release.py check
"""

from __future__ import annotations

import argparse
import datetime
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PYTHON_TA_PYPROJECT = ROOT / "packages/python-ta/pyproject.toml"
PYTHON_TA_Z3_PYPROJECT = ROOT / "packages/python-ta-z3/pyproject.toml"
PYTHON_TA_CHANGELOG = ROOT / "packages/python-ta/CHANGELOG.md"
PYTHON_TA_Z3_CHANGELOG = ROOT / "packages/python-ta-z3/CHANGELOG.md"
CITATION = ROOT / "CITATION.cff"
PR_TEMPLATE = ROOT / ".github/PULL_REQUEST_TEMPLATE.md"

# The first `version = "..."` line, which is in the [project] table at the top of each pyproject.toml
VERSION_PATTERN = re.compile(r'^version = "([^"]+)"$', re.MULTILINE)
# The exact python-ta-z3 version pinned in python-ta's z3 extra
Z3_PIN_PATTERN = re.compile(r'("python-ta-z3\s*==\s*)([^"]+)(")')
RELEASE_VERSION_PATTERN = re.compile(r"\d+\.\d+\.\d+")

UNRELEASED_HEADING = "## Unreleased"
UNRELEASED_TEMPLATE = """## Unreleased

### ✨ Enhancements

### 💫 New checkers

### 🐛 Bug fixes

### 🔧 Internal changes

"""


class ReleaseError(Exception):
    """Raised when the release metadata is inconsistent or a release can't be prepared."""


def read_version(pyproject: Path) -> str:
    """Return the package version declared in the given pyproject.toml."""
    match = VERSION_PATTERN.search(pyproject.read_text(encoding="utf-8"))
    if match is None:
        raise ReleaseError(f"No version found in {pyproject.relative_to(ROOT)}")
    return match.group(1)


def read_z3_pin() -> str:
    """Return the python-ta-z3 version pinned in python-ta's z3 extra."""
    match = Z3_PIN_PATTERN.search(PYTHON_TA_PYPROJECT.read_text(encoding="utf-8"))
    if match is None:
        raise ReleaseError(
            f'No "python-ta-z3 == ..." pin found in {PYTHON_TA_PYPROJECT.relative_to(ROOT)}'
        )
    return match.group(2)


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
    if z3_pin != python_ta_z3_version:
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


def version_tuple(version: str) -> tuple[int, ...]:
    """Return the leading release numbers of the given version, e.g. (2, 13, 0) for 2.13.0.dev."""
    match = re.match(r"\d+(\.\d+)*", version)
    return tuple(int(part) for part in match.group(0).split(".")) if match else ()


def validate_new_version(version: str) -> None:
    """Raise a ReleaseError if the given version can't be released."""
    if not RELEASE_VERSION_PATTERN.fullmatch(version):
        raise ReleaseError(f"Version must have the form X.Y.Z, got {version!r}")

    current = read_version(PYTHON_TA_PYPROJECT)
    is_dev_of_new = current != version and version_tuple(current) == version_tuple(version)
    if version_tuple(version) <= version_tuple(current) and not is_dev_of_new:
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
    for pyproject in (PYTHON_TA_PYPROJECT, PYTHON_TA_Z3_PYPROJECT):
        text = pyproject.read_text(encoding="utf-8")
        text = VERSION_PATTERN.sub(f'version = "{version}"', text, count=1)
        if pyproject == PYTHON_TA_PYPROJECT:
            text = Z3_PIN_PATTERN.sub(rf"\g<1>{version}\g<3>", text, count=1)
        write(pyproject, text)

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
        f"`python scripts/release.py prepare {version} --pr`, and:\n\n"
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


def main() -> int:
    """Run the command given on the command line, returning a shell exit status."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    subparsers = parser.add_subparsers(dest="command", required=True)
    subparsers.add_parser("check", help="check that the release metadata is consistent")
    prepare_parser = subparsers.add_parser("prepare", help="prepare a release")
    prepare_parser.add_argument("version", help="the version to release, e.g. 2.14.0")
    prepare_parser.add_argument(
        "--date",
        default=datetime.date.today().isoformat(),
        help="the release date for the changelogs and CITATION.cff (default: today)",
    )
    prepare_parser.add_argument(
        "--pr",
        action="store_true",
        help="prepare the release on a new release-vX.Y.Z branch, then commit, push, and open "
        "a pull request",
    )
    args = parser.parse_args()

    try:
        if args.command == "check":
            problems = check()
            for problem in problems:
                print(f"error: {problem}", file=sys.stderr)
            if not problems:
                print("Release metadata is consistent.")
            return 1 if problems else 0

        if args.pr:
            if run(["git", "status", "--porcelain", "--untracked-files=no"], capture=True).strip():
                raise ReleaseError("--pr requires a working tree with no uncommitted changes")
            validate_new_version(args.version)
            run(["git", "switch", "-c", f"release-v{args.version}"])
        prepare(args.version, args.date)
        if args.pr:
            open_pull_request(args.version)
        else:
            print(f"Prepared release v{args.version}. Review the changes with `git diff`.")
        return 0
    except ReleaseError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
