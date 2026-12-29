# gh-XXXXXX: Fix assert_any_call() after a call that does not match the spec

`_AnyComparer.__contains__()` now skips recorded calls for which `_call_matcher()` returned an exception. An expected call that does not match the spec never gets there, so such an entry cannot be what is searched for. This also fixes `assert_any_await()`.
