# gh-XXXXXX: Fix wsgiref.validate for a missing SCRIPT_NAME or PATH_INFO

The two messages use `environ.get()`, like the checks themselves. `wsgi.url_scheme` is added to the list of required keys, so that a missing one is an AssertionError.
