# gh-XXXXXX: Fix SyntaxError in modulefinder for `from package import module`

`_safe_import_hook()` now handles a `SyntaxError` in a module of the `from` list in the same way as for `import package.module`: the module is added to the bad modules. The test covers an absolute and a relative import.
