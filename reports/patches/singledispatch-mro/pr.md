# gh-XXXXXX: Use the real MRO in singledispatch if there are no implicit ABCs

`singledispatch` computes its own linearization so that it can insert ABCs that a class is only registered with. That computation can put a base class before an ABC that precedes it in `cls.__mro__`, and then the wrong implementation is called.

If none of the registered types is such an implicit ABC, there is nothing to insert, so `_compose_mro()` now returns `cls.__mro__`. Added a regression test.

This does not change the case where an implicit ABC is also registered; the order can still differ from `cls.__mro__` there. Merging with the full list of bases would fix more of it, but makes some calls that work today fail with "Inconsistent hierarchy".
