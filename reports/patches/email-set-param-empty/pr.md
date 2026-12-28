# gh-XXXXXX: Replace an empty parameter in email.message.Message.set_param()

`set_param()` now asks whether the parameter is absent (`get_param()` returns `None`), not whether its value is empty. Previously a second parameter with the same name was added, and `get_param()` still returned the empty one.
