# Checks for the ConfigParser defaults fix

Date: 2026-12-27. Bug record: `bugs/corelibs-configparser-init-unnamed-defaults.yaml`.

## Tests

Linux x86_64, existing main build c76d734c1d (3.16.0a2+dev), with the changed files first on the path; nothing was built.

- The example raises the AttributeError on 3.14.4, 3.15.2 and main.
- `test_configparser` with the new test and without the fix: 384 run, 1 error (`test_defaults_in_unnamed_section`, for
  `ConfigParser`; `RawConfigParser` passes). With the fix: 384 run, OK, 5 skipped. `test_logging` with the fix: OK.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`). Not checked against a newer main.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

configparser UNNAMED_SECTION; configparser unnamed section defaults; _allow_unnamed_section; configparser default_section
AttributeError; configparser allow_unnamed_section. **No duplicate found.** Closest: #154596 (open, PR 154597): `write()` puts
the items of the unnamed section behind the `[DEFAULT]` header. Another cause, but the PR changes the same two files.

## Questions a reviewer might ask

- *Is UNNAMED_SECTION allowed as the default section?* The docs do not say. It works for `RawConfigParser`, and for
  `ConfigParser` without defaults. If it should be refused, that needs an error of its own.
- *With allow_unnamed_section=False?* `ConfigParser` now raises UnnamedSectionDisabledError, as `add_section()` does,
  and not AttributeError.
