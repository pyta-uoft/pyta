"""Regression tests for Unicode source positions in PythonTA reporters."""

import json
from io import StringIO
from pathlib import Path

from python_ta import check_all
from python_ta.reporters.color_reporter import ColorReporter

FIXTURE_PATH = str(Path(__file__).parents[1] / "fixtures" / "reporters" / "unicode_reporters.py")


def _report(reporter_name: str) -> str:
    """Run PythonTA on the Unicode fixture using the given reporter."""
    output = StringIO()
    check_all(
        FIXTURE_PATH,
        config={
            "output-format": reporter_name,
            "disable": ["all"],
            "enable": ["undefined-variable"],
        },
        output=output,
    )
    return output.getvalue()


def test_plain_reporter_highlights_full_identifier() -> None:
    """Test that the plain reporter underlines the complete identifier."""
    output = _report("pyta-plain")

    assert '    6      return "é" + undefined' in output
    assert "                        ‾‾‾‾‾‾‾‾‾" in output


def test_plain_reporter_highlights_non_ascii_identifier() -> None:
    """Test that the plain reporter underlines only the complete non-ASCII identifier."""
    output = _report("pyta-plain")

    assert "   11      return undéfined + 1" in output
    assert "                  ‾‾‾‾‾‾‾‾‾\n" in output


def test_color_reporter_highlights_full_identifier() -> None:
    """Test that the color reporter highlights the complete identifier."""
    output = _report("pyta-color")
    highlighted_identifier = (
        ColorReporter._COLOURING["highlight"] + "undefined" + ColorReporter._COLOURING["reset"]
    )

    assert highlighted_identifier in output


def test_color_reporter_highlights_non_ascii_identifier() -> None:
    """Test that the color reporter highlights only the non-ASCII identifier."""
    output = _report("pyta-color")
    highlighted_identifier = (
        ColorReporter._COLOURING["highlight"] + "undéfined" + ColorReporter._COLOURING["reset"]
    )

    assert highlighted_identifier in output


def test_html_reporter_highlights_full_identifier() -> None:
    """Test that the HTML reporter highlights the complete identifier."""
    output = _report("pyta-html")

    assert (
        '<span class="highlight-pyta">' '<span class="pygments-n">undefined</span>' "</span>"
    ) in output


def test_html_reporter_highlights_non_ascii_identifier() -> None:
    """Test that the HTML reporter highlights only the non-ASCII identifier."""
    output = _report("pyta-html")

    assert (
        '<span class="highlight-pyta">' '<span class="pygments-n">undéfined</span>' "</span>"
    ) in output


def test_json_reporter_preserves_utf8_byte_offsets() -> None:
    """Test that JSON continues to expose Pylint's UTF-8 byte offsets."""
    output = json.loads(_report("pyta-json"))
    messages = output[0]["msgs"]
    message = messages[0]

    assert message["column"] == 18
    assert message["end_column"] == 27
    assert message["column_end"] == 27
    assert 'return "é" + undefined' in message["snippet"]

    unicode_identifier_message = next(
        message for message in messages if "undéfined" in message["msg"]
    )
    assert unicode_identifier_message["column"] == 11
    assert unicode_identifier_message["end_column"] == 21
    assert unicode_identifier_message["column_end"] == 21
    assert "return undéfined + 1" in unicode_identifier_message["snippet"]
