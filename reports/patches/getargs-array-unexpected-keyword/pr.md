# gh-XXXXXX: Name the unexpected keyword in PyArg_ParseArrayAndKeywords()

The loop that looks for the unexpected keyword stopped at `nkwargs`, which is lowered for each keyword already used. It now goes through all of `kwnames`, as `error_unexpected_keyword_arg()` does.
