# gh-XXXXXX: Keep dotted base classes in pyclbr

A base class written as `module.Class` is now added to `Class.super` as a string if the module was not read, as already happens if the class is not found in a module that was read. IDLE's class browser accepts strings in this list.
