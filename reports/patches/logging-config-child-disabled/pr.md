# gh-XXXXXX: Enable children of configured loggers in logging.config

If a logger was disabled by an earlier configuration and a new one names its parent, `_handle_existing_loggers()` reset its level, handlers and `propagate`, but left it disabled. It is now enabled, like the parent (gh-90195).
