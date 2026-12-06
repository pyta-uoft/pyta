# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

### ✨ Enhancements

### 💫 New checkers

### 🐛 Bug fixes

### 🔧 Internal changes

## [2.14.0] - 2026-12-05

### ✨ Enhancements

- Added handling in `Z3Parser.apply_unary_op` for unary operation `-`
- Extended `Z3Parser.parse_call` to support parsing for the `len()`, `abs()`, `round()`, `sum()`, `min()`, and `max()` Python built-in functions

### 🐛 Bug fixes

- Edited `Z3Parser.parse` to convert Python constants into corresponding Z3 expressions
- Fixed `Z3Parser.parse_subscript_op` to handle negative string indexing
- Added index size constraints to `Z3Parser` for string indexing
- Edited `Z3Parser.parse_subscript_op` to correctly clamp bounds in string slicing

### 🔧 Internal changes

- Pinned `z3-solver` version to `~= 5.4.2` (previously unpinned)
- Updated to astroid v4.3
- Modified `Z3Parser.apply_name` to set initial variable names as `<name>!0` to align with variable versioning in `Z3Environment`
- Added GPL-3.0-only license metadata to match the project `LICENSE` file, and included the `LICENSE` file in distributions.

## [2.13.1] - 2026-08-13

No changes.

## [2.13.0] - 2026-08-12

Initial release!
