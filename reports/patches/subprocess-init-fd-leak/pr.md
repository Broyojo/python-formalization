# gh-XXXXXX: Fix descriptor leak in subprocess.Popen if a pipe's file object cannot be created

If a file object for one of the pipes could not be created, for example because of an unknown encoding, the parent's ends of the later pipes stayed open. They are now closed in the cleanup.

A descriptor is taken off the list before it is passed to `io.open()`, which may close it when it fails. Closing it again could close a file of another thread.
