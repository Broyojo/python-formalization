<!-- title: wsgiref.validate: KeyError if SCRIPT_NAME or PATH_INFO is missing -->
### Bug report

```python
from wsgiref.util import setup_testing_defaults
from wsgiref.validate import validator

def app(environ, start_response):
    start_response('200 OK', [('Content-Type', 'text/plain')])
    return [b'x']

environ = {'QUERY_STRING': ''}
setup_testing_defaults(environ)
del environ['SCRIPT_NAME']
validator(app)(environ, lambda *args: None)
```

```
KeyError: 'SCRIPT_NAME'
```

PEP 3333 allows omitting `SCRIPT_NAME` or `PATH_INFO` if it would be empty, and `check_environ()` reads them with `environ.get()`. But the error message is formatted with `environ['SCRIPT_NAME']` before the check is made. For the same reason the message "One of SCRIPT_NAME or PATH_INFO are required" can never be seen.

A missing `wsgi.url_scheme` is a KeyError too, while the other required keys give an AssertionError.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
