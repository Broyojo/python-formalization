import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Tf.SpoolSpec

/-! Wrong functions: none of them fulfils the statement of SpoolSpec.lean. -/

namespace PyLean.TextLibs.Tf
open PyLean.TextLibs.Sh
/-- `spool.__init__`: the opposite of `_ in _` -/
theorem spoolInit_wrong1 : Refuted (spoolInit_only tW) (fun a => spoolInit (deny "_ in _" tW) a.1 a.2.1 a.2.2) :=
  bad spoolInit_only tW, (⟨(.at 3 [0]), (.at 3 [5]), (.at 3 [5]), (.at 3 [5]), (.at 3 [3]), (.at 3 [2]), (.at 3 [5]), (.at 3 [3])⟩, (.at 3 [2]), (.at 3 [4])), { tape := [{ b := true }, { raise := some (errV "OSError" 1) }] }
/-- `spool.__init__`: without `_max_size` -/
theorem spoolInit_wrong2 : Refuted (spoolInit_only tW) (fun a => spoolInit (skip "_max_size" tW) a.1 a.2.1 a.2.2) :=
  bad spoolInit_only tW, (⟨(.at 3 [3]), (.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 3 [3]), (.at 3 [2]), (.at 3 [3]), (.at 3 [5])⟩, (.at 3 [0]), (.at 3 [3])), { tape := [{ b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `spool.__init__`: without `_rolled` -/
theorem spoolInit_wrong3 : Refuted (spoolInit_only tW) (fun a => spoolInit (skip "_rolled" tW) a.1 a.2.1 a.2.2) :=
  bad spoolInit_only tW, (⟨(.at 3 [3]), (.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 3 [3]), (.at 3 [2]), (.at 3 [3]), (.at 3 [5])⟩, (.at 3 [0]), (.at 3 [3])), { tape := [{ b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `spool.__init__`: without `_TemporaryFileArgs` -/
theorem spoolInit_wrong4 : Refuted (spoolInit_only tW) (fun a => spoolInit (skip "_TemporaryFileArgs" tW) a.1 a.2.1 a.2.2) :=
  bad spoolInit_only tW, (⟨(.at 3 [3]), (.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 3 [3]), (.at 3 [2]), (.at 3 [3]), (.at 3 [5])⟩, (.at 3 [0]), (.at 3 [3])), { tape := [{ b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `spool.__init__`: the encoding is not looked up -/
theorem spoolInit_wrong5 : Refuted (spoolInit_only tW) (fun a => spoolInit (skip1 "_io.text_encoding(_)" tW) a.1 a.2.1 a.2.2) :=
  bad spoolInit_only tW, (⟨(.at 3 [0]), (.at 3 [2]), (.at 3 [3]), (.at 3 [1]), (.at 3 [2]), (.at 3 [3]), (.at 3 [5]), (.at 3 [4])⟩, (.at 3 [5]), (.at 3 [5])), { tape := [{}, { raise := some (errV "OSError" 2) }] }
/-- `spool._check`: the opposite of every truth -/
theorem spoolCheck_wrong1 : Refuted (check_only tW) (fun a => spoolCheck (denyAll tW) a.1 a.2) :=
  bad check_only tW, ((.at 3 [1]), (.at 3 [0])), { tape := [{ o := (.at 3 [2]) }, { b := true }] }
/-- `spool._check`: the opposite of `_ > _` -/
theorem spoolCheck_wrong2 : Refuted (check_only tW) (fun a => spoolCheck (deny "_ > _" tW) a.1 a.2) :=
  bad check_only tW, ((.at 3 [1]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, {}, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [5]) }, {}] }
/-- `spool._check`: without `_.rollover()` -/
theorem spoolCheck_wrong3 : Refuted (check_only tW) (fun a => spoolCheck (skip "_.rollover()" tW) a.1 a.2) :=
  bad check_only tW, ((.at 3 [5]), (.at 3 [5])), { tape := [{ o := (.at 3 [5]) }, {}, { o := (.at 3 [1]) }, { b := true }, { o := (.at 3 [1]) }, { b := true }, { o := (.at 3 [5]) }] }
/-- `spool._check`: `_ >= _` in place of `_ > _` -/
theorem spoolCheck_wrong4 : Refuted (check_only tW) (fun a => spoolCheck (swap "_ > _" "_ >= _" tW) a.1 a.2) :=
  bad check_only tW, ((.at 3 [1]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, {}, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [5]) }, {}] }
/-- `spool._check`: `max_size` in place of `_max_size` -/
theorem spoolCheck_wrong5 : Refuted (check_only tW) (fun a => spoolCheck (swap "_max_size" "max_size" tW) a.1 a.2) :=
  bad check_only tW, ((.at 3 [3]), (.at 3 [5])), { tape := [{ o := (.at 3 [0]) }, {}, { o := (.at 3 [2]) }, {}] }
/-- `spool.rollover`: the position is lost -/
theorem spoolRollover_wrong1 : Refuted (roll_only tW) (fun a => rollover (skip "_.seek(_, _)" tW) a) :=
  bad roll_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.rollover`: the contents are lost -/
theorem spoolRollover_wrong2 : Refuted (roll_only tW) (fun a => rollover (skip "_.write(_)" tW) a) :=
  bad roll_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.rollover`: the opposite of `hasattr(_, 'buffer')` -/
theorem spoolRollover_wrong3 : Refuted (roll_only tW) (fun a => rollover (deny "hasattr(_, 'buffer')" tW) a) :=
  bad roll_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [4]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { b := true }, { raise := some (errV "ValueError" 0) }] }
/-- `spool.rollover`: it is not marked as rolled over -/
theorem spoolRollover_wrong4 : Refuted (roll_only tW) (fun a => rollover (skip "_rolled" tW) a) :=
  bad roll_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.rollover`: the old file stays -/
theorem spoolRollover_wrong5 : Refuted (roll_only tW) (fun a => rollover (skip "_file" tW) a) :=
  bad roll_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { raise := some (errV "OSError" 2) }] }
/-- `spool.rollover`: the opposite of every truth -/
theorem spoolRollover_wrong6 : Refuted (roll_only tW) (fun a => rollover (denyAll tW) a) :=
  bad roll_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [4]) }, { b := true }] }
/-- `spool.__enter__`: the opposite of every truth -/
theorem spoolEnter_wrong1 : Refuted (spoolEnter_only tW) (fun a => spoolEnter (denyAll tW) a) :=
  bad spoolEnter_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `spool.__enter__`: asks the object itself -/
theorem spoolEnter_wrong2 : Refuted (spoolEnter_only tW) (fun a => spoolEnter (skip1 "_file" tW) a) :=
  bad spoolEnter_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `spool.__enter__`: `OSError` in place of `ValueError` -/
theorem spoolEnter_wrong3 : Refuted (spoolEnter_only tW) (fun a => spoolEnter (swap "ValueError" "OSError" tW) a) :=
  bad spoolEnter_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `spool.__enter__`: `_closed` in place of `closed` -/
theorem spoolEnter_wrong4 : Refuted (spoolEnter_only tW) (fun a => spoolEnter (swap "closed" "_closed" tW) a) :=
  bad spoolEnter_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `spool.__del__`: the opposite of every truth -/
theorem spoolDel_wrong1 : Refuted (spoolDel_only tW) (fun a => spoolDel (denyAll tW) a) :=
  bad spoolDel_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [3]) }, { b := true }] }
/-- `spool.__del__`: without `_.close()` -/
theorem spoolDel_wrong2 : Refuted (spoolDel_only tW) (fun a => spoolDel (skip "_.close()" tW) a) :=
  bad spoolDel_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [1]) }, {}, {}, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `spool.__del__`: without `_warnings.warn(_, _, stacklevel=_, source=_)` -/
theorem spoolDel_wrong3 : Refuted (spoolDel_only tW) (fun a => spoolDel (skip "_warnings.warn(_, _, stacklevel=_, source=_)" tW) a) :=
  bad spoolDel_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [1]) }, {}, {}, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `spool.__del__`: 1 in place of 2 -/
theorem spoolDel_wrong4 : Refuted (spoolDel_only tW) (fun a => spoolDel (int' 2 1 tW) a) :=
  bad spoolDel_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [1]) }, {}, {}, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `spool.__exit__`: without `_.close()` -/
theorem spoolExit_wrong1 : Refuted (none_only tW "_.close()") (fun a => passNone (skip "_.close()" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [2]), [(.at 3 [5]), (.at 3 [4]), (.at 3 [1])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `spool.__exit__`: `_.flush()` in place of `_.close()` -/
theorem spoolExit_wrong2 : Refuted (none_only tW "_.close()") (fun a => passNone (swap "_.close()" "_.flush()" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [2]), [(.at 3 [5]), (.at 3 [4]), (.at 3 [1])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `spool.__exit__`: calls the object itself -/
theorem spoolExit_wrong3 : Refuted (none_only tW "_.close()") (fun a => passNone (skip1 "_file" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [2]), [(.at 3 [5]), (.at 3 [4]), (.at 3 [1])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `spool.__exit__`: `file` in place of `_file` -/
theorem spoolExit_wrong4 : Refuted (none_only tW "_.close()") (fun a => passNone (swap "_file" "file" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [2]), [(.at 3 [5]), (.at 3 [4]), (.at 3 [1])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `spool.close`: without `_.close()` -/
theorem spoolClose_wrong1 : Refuted (none_only tW "_.close()") (fun a => passNone (skip "_.close()" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `spool.close`: `_.flush()` in place of `_.close()` -/
theorem spoolClose_wrong2 : Refuted (none_only tW "_.close()") (fun a => passNone (swap "_.close()" "_.flush()" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `spool.close`: calls the object itself -/
theorem spoolClose_wrong3 : Refuted (none_only tW "_.close()") (fun a => passNone (skip1 "_file" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `spool.close`: `file` in place of `_file` -/
theorem spoolClose_wrong4 : Refuted (none_only tW "_.close()") (fun a => passNone (swap "_file" "file" tW) "_.close()" a.1 a.2) :=
  bad none_only tW "_.close()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `spool.flush`: without `_.flush()` -/
theorem spoolFlush_wrong1 : Refuted (none_only tW "_.flush()") (fun a => passNone (skip "_.flush()" tW) "_.flush()" a.1 a.2) :=
  bad none_only tW "_.flush()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.flush`: `_.close()` in place of `_.flush()` -/
theorem spoolFlush_wrong2 : Refuted (none_only tW "_.flush()") (fun a => passNone (swap "_.flush()" "_.close()" tW) "_.flush()" a.1 a.2) :=
  bad none_only tW "_.flush()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.flush`: calls the object itself -/
theorem spoolFlush_wrong3 : Refuted (none_only tW "_.flush()") (fun a => passNone (skip1 "_file" tW) "_.flush()" a.1 a.2) :=
  bad none_only tW "_.flush()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.flush`: `file` in place of `_file` -/
theorem spoolFlush_wrong4 : Refuted (none_only tW "_.flush()") (fun a => passNone (swap "_file" "file" tW) "_.flush()" a.1 a.2) :=
  bad none_only tW "_.flush()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.__iter__`: without `iter(_)` -/
theorem spoolIter_wrong1 : Refuted (pass_only tW "iter(_)") (fun a => passOn (skip "iter(_)" tW) "iter(_)" a.1 a.2) :=
  bad pass_only tW "iter(_)", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.__iter__`: `_.readlines(*_)` in place of `iter(_)` -/
theorem spoolIter_wrong2 : Refuted (pass_only tW "iter(_)") (fun a => passOn (swap "iter(_)" "_.readlines(*_)" tW) "iter(_)" a.1 a.2) :=
  bad pass_only tW "iter(_)", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.__iter__`: calls the object itself -/
theorem spoolIter_wrong3 : Refuted (pass_only tW "iter(_)") (fun a => passOn (skip1 "_file" tW) "iter(_)" a.1 a.2) :=
  bad pass_only tW "iter(_)", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.__iter__`: `file` in place of `_file` -/
theorem spoolIter_wrong4 : Refuted (pass_only tW "iter(_)") (fun a => passOn (swap "_file" "file" tW) "iter(_)" a.1 a.2) :=
  bad pass_only tW "iter(_)", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.isatty`: without `_.isatty()` -/
theorem spoolIsatty_wrong1 : Refuted (pass_only tW "_.isatty()") (fun a => passOn (skip "_.isatty()" tW) "_.isatty()" a.1 a.2) :=
  bad pass_only tW "_.isatty()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.isatty`: `_.seekable()` in place of `_.isatty()` -/
theorem spoolIsatty_wrong2 : Refuted (pass_only tW "_.isatty()") (fun a => passOn (swap "_.isatty()" "_.seekable()" tW) "_.isatty()" a.1 a.2) :=
  bad pass_only tW "_.isatty()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.isatty`: calls the object itself -/
theorem spoolIsatty_wrong3 : Refuted (pass_only tW "_.isatty()") (fun a => passOn (skip1 "_file" tW) "_.isatty()" a.1 a.2) :=
  bad pass_only tW "_.isatty()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.isatty`: `file` in place of `_file` -/
theorem spoolIsatty_wrong4 : Refuted (pass_only tW "_.isatty()") (fun a => passOn (swap "_file" "file" tW) "_.isatty()" a.1 a.2) :=
  bad pass_only tW "_.isatty()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.readable`: without `_.readable()` -/
theorem spoolReadable_wrong1 : Refuted (pass_only tW "_.readable()") (fun a => passOn (skip "_.readable()" tW) "_.readable()" a.1 a.2) :=
  bad pass_only tW "_.readable()", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.readable`: `_.writable()` in place of `_.readable()` -/
theorem spoolReadable_wrong2 : Refuted (pass_only tW "_.readable()") (fun a => passOn (swap "_.readable()" "_.writable()" tW) "_.readable()" a.1 a.2) :=
  bad pass_only tW "_.readable()", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.readable`: calls the object itself -/
theorem spoolReadable_wrong3 : Refuted (pass_only tW "_.readable()") (fun a => passOn (skip1 "_file" tW) "_.readable()" a.1 a.2) :=
  bad pass_only tW "_.readable()", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.readable`: `file` in place of `_file` -/
theorem spoolReadable_wrong4 : Refuted (pass_only tW "_.readable()") (fun a => passOn (swap "_file" "file" tW) "_.readable()" a.1 a.2) :=
  bad pass_only tW "_.readable()", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.seekable`: without `_.seekable()` -/
theorem spoolSeekable_wrong1 : Refuted (pass_only tW "_.seekable()") (fun a => passOn (skip "_.seekable()" tW) "_.seekable()" a.1 a.2) :=
  bad pass_only tW "_.seekable()", ((.at 3 [1]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.seekable`: `_.readable()` in place of `_.seekable()` -/
theorem spoolSeekable_wrong2 : Refuted (pass_only tW "_.seekable()") (fun a => passOn (swap "_.seekable()" "_.readable()" tW) "_.seekable()" a.1 a.2) :=
  bad pass_only tW "_.seekable()", ((.at 3 [1]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.seekable`: calls the object itself -/
theorem spoolSeekable_wrong3 : Refuted (pass_only tW "_.seekable()") (fun a => passOn (skip1 "_file" tW) "_.seekable()" a.1 a.2) :=
  bad pass_only tW "_.seekable()", ((.at 3 [1]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.seekable`: `file` in place of `_file` -/
theorem spoolSeekable_wrong4 : Refuted (pass_only tW "_.seekable()") (fun a => passOn (swap "_file" "file" tW) "_.seekable()" a.1 a.2) :=
  bad pass_only tW "_.seekable()", ((.at 3 [1]), []), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.tell`: without `_.tell()` -/
theorem spoolTell_wrong1 : Refuted (pass_only tW "_.tell()") (fun a => passOn (skip "_.tell()" tW) "_.tell()" a.1 a.2) :=
  bad pass_only tW "_.tell()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `spool.tell`: `_.fileno()` in place of `_.tell()` -/
theorem spoolTell_wrong2 : Refuted (pass_only tW "_.tell()") (fun a => passOn (swap "_.tell()" "_.fileno()" tW) "_.tell()" a.1 a.2) :=
  bad pass_only tW "_.tell()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `spool.tell`: calls the object itself -/
theorem spoolTell_wrong3 : Refuted (pass_only tW "_.tell()") (fun a => passOn (skip1 "_file" tW) "_.tell()" a.1 a.2) :=
  bad pass_only tW "_.tell()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `spool.tell`: `file` in place of `_file` -/
theorem spoolTell_wrong4 : Refuted (pass_only tW "_.tell()") (fun a => passOn (swap "_file" "file" tW) "_.tell()" a.1 a.2) :=
  bad pass_only tW "_.tell()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `spool.writable`: without `_.writable()` -/
theorem spoolWritable_wrong1 : Refuted (pass_only tW "_.writable()") (fun a => passOn (skip "_.writable()" tW) "_.writable()" a.1 a.2) :=
  bad pass_only tW "_.writable()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.writable`: `_.readable()` in place of `_.writable()` -/
theorem spoolWritable_wrong2 : Refuted (pass_only tW "_.writable()") (fun a => passOn (swap "_.writable()" "_.readable()" tW) "_.writable()" a.1 a.2) :=
  bad pass_only tW "_.writable()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.writable`: calls the object itself -/
theorem spoolWritable_wrong3 : Refuted (pass_only tW "_.writable()") (fun a => passOn (skip1 "_file" tW) "_.writable()" a.1 a.2) :=
  bad pass_only tW "_.writable()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.writable`: `file` in place of `_file` -/
theorem spoolWritable_wrong4 : Refuted (pass_only tW "_.writable()") (fun a => passOn (swap "_file" "file" tW) "_.writable()" a.1 a.2) :=
  bad pass_only tW "_.writable()", ((.at 3 [5]), []), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.detach`: without `_.detach()` -/
theorem spoolDetach_wrong1 : Refuted (pass_only tW "_.detach()") (fun a => passOn (skip "_.detach()" tW) "_.detach()" a.1 a.2) :=
  bad pass_only tW "_.detach()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [1]) }] }
/-- `spool.detach`: `_.getvalue()` in place of `_.detach()` -/
theorem spoolDetach_wrong2 : Refuted (pass_only tW "_.detach()") (fun a => passOn (swap "_.detach()" "_.getvalue()" tW) "_.detach()" a.1 a.2) :=
  bad pass_only tW "_.detach()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [1]) }] }
/-- `spool.detach`: calls the object itself -/
theorem spoolDetach_wrong3 : Refuted (pass_only tW "_.detach()") (fun a => passOn (skip1 "_file" tW) "_.detach()" a.1 a.2) :=
  bad pass_only tW "_.detach()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [1]) }] }
/-- `spool.detach`: `file` in place of `_file` -/
theorem spoolDetach_wrong4 : Refuted (pass_only tW "_.detach()") (fun a => passOn (swap "_file" "file" tW) "_.detach()" a.1 a.2) :=
  bad pass_only tW "_.detach()", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [1]) }] }
/-- `spool.readinto`: without `_.readinto(_)` -/
theorem spoolReadinto_wrong1 : Refuted (pass_only tW "_.readinto(_)") (fun a => passOn (skip "_.readinto(_)" tW) "_.readinto(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto(_)", ((.at 3 [4]), [(.at 3 [0])]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.readinto`: `_.readinto1(_)` in place of `_.readinto(_)` -/
theorem spoolReadinto_wrong2 : Refuted (pass_only tW "_.readinto(_)") (fun a => passOn (swap "_.readinto(_)" "_.readinto1(_)" tW) "_.readinto(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto(_)", ((.at 3 [4]), [(.at 3 [0])]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.readinto`: calls the object itself -/
theorem spoolReadinto_wrong3 : Refuted (pass_only tW "_.readinto(_)") (fun a => passOn (skip1 "_file" tW) "_.readinto(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto(_)", ((.at 3 [4]), [(.at 3 [0])]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.readinto`: `file` in place of `_file` -/
theorem spoolReadinto_wrong4 : Refuted (pass_only tW "_.readinto(_)") (fun a => passOn (swap "_file" "file" tW) "_.readinto(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto(_)", ((.at 3 [4]), [(.at 3 [0])]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `spool.readinto1`: without `_.readinto1(_)` -/
theorem spoolReadinto1_wrong1 : Refuted (pass_only tW "_.readinto1(_)") (fun a => passOn (skip "_.readinto1(_)" tW) "_.readinto1(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto1(_)", ((.at 3 [3]), [(.at 3 [5])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.readinto1`: `_.readinto(_)` in place of `_.readinto1(_)` -/
theorem spoolReadinto1_wrong2 : Refuted (pass_only tW "_.readinto1(_)") (fun a => passOn (swap "_.readinto1(_)" "_.readinto(_)" tW) "_.readinto1(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto1(_)", ((.at 3 [3]), [(.at 3 [5])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.readinto1`: calls the object itself -/
theorem spoolReadinto1_wrong3 : Refuted (pass_only tW "_.readinto1(_)") (fun a => passOn (skip1 "_file" tW) "_.readinto1(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto1(_)", ((.at 3 [3]), [(.at 3 [5])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.readinto1`: `file` in place of `_file` -/
theorem spoolReadinto1_wrong4 : Refuted (pass_only tW "_.readinto1(_)") (fun a => passOn (swap "_file" "file" tW) "_.readinto1(_)" a.1 a.2) :=
  bad pass_only tW "_.readinto1(_)", ((.at 3 [3]), [(.at 3 [5])]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.read`: without `_.read(*_)` -/
theorem spoolRead_wrong1 : Refuted (pass_only tW "_.read(*_)") (fun a => passOn (skip "_.read(*_)" tW) "_.read(*_)" a.1 a.2) :=
  bad pass_only tW "_.read(*_)", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.read`: `_.read1(*_)` in place of `_.read(*_)` -/
theorem spoolRead_wrong2 : Refuted (pass_only tW "_.read(*_)") (fun a => passOn (swap "_.read(*_)" "_.read1(*_)" tW) "_.read(*_)" a.1 a.2) :=
  bad pass_only tW "_.read(*_)", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.read`: calls the object itself -/
theorem spoolRead_wrong3 : Refuted (pass_only tW "_.read(*_)") (fun a => passOn (skip1 "_file" tW) "_.read(*_)" a.1 a.2) :=
  bad pass_only tW "_.read(*_)", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.read`: `file` in place of `_file` -/
theorem spoolRead_wrong4 : Refuted (pass_only tW "_.read(*_)") (fun a => passOn (swap "_file" "file" tW) "_.read(*_)" a.1 a.2) :=
  bad pass_only tW "_.read(*_)", ((.at 3 [2]), []), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.read1`: without `_.read1(*_)` -/
theorem spoolRead1_wrong1 : Refuted (pass_only tW "_.read1(*_)") (fun a => passOn (skip "_.read1(*_)" tW) "_.read1(*_)" a.1 a.2) :=
  bad pass_only tW "_.read1(*_)", ((.at 3 [0]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.read1`: `_.read(*_)` in place of `_.read1(*_)` -/
theorem spoolRead1_wrong2 : Refuted (pass_only tW "_.read1(*_)") (fun a => passOn (swap "_.read1(*_)" "_.read(*_)" tW) "_.read1(*_)" a.1 a.2) :=
  bad pass_only tW "_.read1(*_)", ((.at 3 [0]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.read1`: calls the object itself -/
theorem spoolRead1_wrong3 : Refuted (pass_only tW "_.read1(*_)") (fun a => passOn (skip1 "_file" tW) "_.read1(*_)" a.1 a.2) :=
  bad pass_only tW "_.read1(*_)", ((.at 3 [0]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.read1`: `file` in place of `_file` -/
theorem spoolRead1_wrong4 : Refuted (pass_only tW "_.read1(*_)") (fun a => passOn (swap "_file" "file" tW) "_.read1(*_)" a.1 a.2) :=
  bad pass_only tW "_.read1(*_)", ((.at 3 [0]), []), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.readline`: without `_.readline(*_)` -/
theorem spoolReadline_wrong1 : Refuted (pass_only tW "_.readline(*_)") (fun a => passOn (skip "_.readline(*_)" tW) "_.readline(*_)" a.1 a.2) :=
  bad pass_only tW "_.readline(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.readline`: `_.readlines(*_)` in place of `_.readline(*_)` -/
theorem spoolReadline_wrong2 : Refuted (pass_only tW "_.readline(*_)") (fun a => passOn (swap "_.readline(*_)" "_.readlines(*_)" tW) "_.readline(*_)" a.1 a.2) :=
  bad pass_only tW "_.readline(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.readline`: calls the object itself -/
theorem spoolReadline_wrong3 : Refuted (pass_only tW "_.readline(*_)") (fun a => passOn (skip1 "_file" tW) "_.readline(*_)" a.1 a.2) :=
  bad pass_only tW "_.readline(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.readline`: `file` in place of `_file` -/
theorem spoolReadline_wrong4 : Refuted (pass_only tW "_.readline(*_)") (fun a => passOn (swap "_file" "file" tW) "_.readline(*_)" a.1 a.2) :=
  bad pass_only tW "_.readline(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `spool.readlines`: without `_.readlines(*_)` -/
theorem spoolReadlines_wrong1 : Refuted (pass_only tW "_.readlines(*_)") (fun a => passOn (skip "_.readlines(*_)" tW) "_.readlines(*_)" a.1 a.2) :=
  bad pass_only tW "_.readlines(*_)", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.readlines`: `_.readline(*_)` in place of `_.readlines(*_)` -/
theorem spoolReadlines_wrong2 : Refuted (pass_only tW "_.readlines(*_)") (fun a => passOn (swap "_.readlines(*_)" "_.readline(*_)" tW) "_.readlines(*_)" a.1 a.2) :=
  bad pass_only tW "_.readlines(*_)", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.readlines`: calls the object itself -/
theorem spoolReadlines_wrong3 : Refuted (pass_only tW "_.readlines(*_)") (fun a => passOn (skip1 "_file" tW) "_.readlines(*_)" a.1 a.2) :=
  bad pass_only tW "_.readlines(*_)", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.readlines`: `file` in place of `_file` -/
theorem spoolReadlines_wrong4 : Refuted (pass_only tW "_.readlines(*_)") (fun a => passOn (swap "_file" "file" tW) "_.readlines(*_)" a.1 a.2) :=
  bad pass_only tW "_.readlines(*_)", ((.at 3 [4]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `spool.seek`: without `_.seek(*_)` -/
theorem spoolSeek_wrong1 : Refuted (pass_only tW "_.seek(*_)") (fun a => passOn (skip "_.seek(*_)" tW) "_.seek(*_)" a.1 a.2) :=
  bad pass_only tW "_.seek(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.seek`: `_.read(*_)` in place of `_.seek(*_)` -/
theorem spoolSeek_wrong2 : Refuted (pass_only tW "_.seek(*_)") (fun a => passOn (swap "_.seek(*_)" "_.read(*_)" tW) "_.seek(*_)" a.1 a.2) :=
  bad pass_only tW "_.seek(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.seek`: calls the object itself -/
theorem spoolSeek_wrong3 : Refuted (pass_only tW "_.seek(*_)") (fun a => passOn (skip1 "_file" tW) "_.seek(*_)" a.1 a.2) :=
  bad pass_only tW "_.seek(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.seek`: `file` in place of `_file` -/
theorem spoolSeek_wrong4 : Refuted (pass_only tW "_.seek(*_)") (fun a => passOn (swap "_file" "file" tW) "_.seek(*_)" a.1 a.2) :=
  bad pass_only tW "_.seek(*_)", ((.at 3 [3]), []), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `spool.closed`: `_closed` in place of `closed` -/
theorem spoolClosed_wrong1 : Refuted (attr_only tW "closed") (fun a => fileAttr (swap "closed" "_closed" tW) "closed" a) :=
  bad attr_only tW "closed", (.at 3 [2]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.closed`: that of the object itself -/
theorem spoolClosed_wrong2 : Refuted (attr_only tW "closed") (fun a => fileAttr (skip1 "_file" tW) "closed" a) :=
  bad attr_only tW "closed", (.at 3 [2]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.closed`: the file -/
theorem spoolClosed_wrong3 : Refuted (attr_only tW "closed") (fun a => fileAttr (skip1 "closed" tW) "closed" a) :=
  bad attr_only tW "closed", (.at 3 [2]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `spool.encoding`: `errors` in place of `encoding` -/
theorem spoolEncoding_wrong1 : Refuted (attr_only tW "encoding") (fun a => fileAttr (swap "encoding" "errors" tW) "encoding" a) :=
  bad attr_only tW "encoding", (.at 3 [3]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.encoding`: that of the object itself -/
theorem spoolEncoding_wrong2 : Refuted (attr_only tW "encoding") (fun a => fileAttr (skip1 "_file" tW) "encoding" a) :=
  bad attr_only tW "encoding", (.at 3 [3]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.encoding`: the file -/
theorem spoolEncoding_wrong3 : Refuted (attr_only tW "encoding") (fun a => fileAttr (skip1 "encoding" tW) "encoding" a) :=
  bad attr_only tW "encoding", (.at 3 [3]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `spool.errors`: `encoding` in place of `errors` -/
theorem spoolErrors_wrong1 : Refuted (attr_only tW "errors") (fun a => fileAttr (swap "errors" "encoding" tW) "errors" a) :=
  bad attr_only tW "errors", (.at 3 [2]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.errors`: that of the object itself -/
theorem spoolErrors_wrong2 : Refuted (attr_only tW "errors") (fun a => fileAttr (skip1 "_file" tW) "errors" a) :=
  bad attr_only tW "errors", (.at 3 [2]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.errors`: the file -/
theorem spoolErrors_wrong3 : Refuted (attr_only tW "errors") (fun a => fileAttr (skip1 "errors" tW) "errors" a) :=
  bad attr_only tW "errors", (.at 3 [2]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }] }
/-- `spool.newlines`: `newline` in place of `newlines` -/
theorem spoolNewlines_wrong1 : Refuted (attr_only tW "newlines") (fun a => fileAttr (swap "newlines" "newline" tW) "newlines" a) :=
  bad attr_only tW "newlines", (.at 3 [0]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.newlines`: that of the object itself -/
theorem spoolNewlines_wrong2 : Refuted (attr_only tW "newlines") (fun a => fileAttr (skip1 "_file" tW) "newlines" a) :=
  bad attr_only tW "newlines", (.at 3 [0]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.newlines`: the file -/
theorem spoolNewlines_wrong3 : Refuted (attr_only tW "newlines") (fun a => fileAttr (skip1 "newlines" tW) "newlines" a) :=
  bad attr_only tW "newlines", (.at 3 [0]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `spool.fileno`: without `_.rollover()` -/
theorem spoolFileno_wrong1 : Refuted (fileno_only tW) (fun a => spoolFileno (skip "_.rollover()" tW) a) :=
  bad fileno_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }] }
/-- `spool.fileno`: without `_.fileno()` -/
theorem spoolFileno_wrong2 : Refuted (fileno_only tW) (fun a => spoolFileno (skip "_.fileno()" tW) a) :=
  bad fileno_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }] }
/-- `spool.fileno`: asks the object itself -/
theorem spoolFileno_wrong3 : Refuted (fileno_only tW) (fun a => spoolFileno (skip1 "_file" tW) a) :=
  bad fileno_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }] }
/-- `spool.mode`: no `except AttributeError` -/
theorem spoolMode_wrong1 : Refuted (mode_only tW) (fun a => spoolMode (lose "AttributeError" tW) a) :=
  bad mode_only tW, (.at 3 [3]), { tape := [{ raise := some (errV "AttributeError" 1) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `spool.mode`: `except AttributeError` takes every exception -/
theorem spoolMode_wrong2 : Refuted (mode_only tW) (fun a => spoolMode (grab "AttributeError" tW) a) :=
  bad mode_only tW, (.at 3 [1]), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `spool.mode`: `buffering` in place of the text `mode` -/
theorem spoolMode_wrong3 : Refuted (mode_only tW) (fun a => spoolMode (text' "mode" "buffering" tW) a) :=
  bad mode_only tW, (.at 3 [3]), { tape := [{ raise := some (errV "AttributeError" 1) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `spool.mode`: `_mode` in place of `mode` -/
theorem spoolMode_wrong4 : Refuted (mode_only tW) (fun a => spoolMode (swap "mode" "_mode" tW) a) :=
  bad mode_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [2]) }] }
/-- `spool.name`: no `except AttributeError` -/
theorem spoolName_wrong1 : Refuted (name_only tW) (fun a => spoolName (lose "AttributeError" tW) a) :=
  bad name_only tW, (.at 3 [5]), { tape := [{ raise := some (errV "AttributeError" 0) }] }
/-- `spool.name`: `except AttributeError` takes every exception -/
theorem spoolName_wrong2 : Refuted (name_only tW) (fun a => spoolName (grab "AttributeError" tW) a) :=
  bad name_only tW, (.at 3 [3]), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `spool.name`: `_name` in place of `name` -/
theorem spoolName_wrong3 : Refuted (name_only tW) (fun a => spoolName (swap "name" "_name" tW) a) :=
  bad name_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `spool.name`: the file -/
theorem spoolName_wrong4 : Refuted (name_only tW) (fun a => spoolName (skip1 "name" tW) a) :=
  bad name_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `spool.truncate`: None is an object as any other -/
theorem spoolTruncate_wrong1 : Refuted (truncate_only tW) (fun a => spoolTruncate (noNone tW) a.1 a.2) :=
  bad truncate_only tW, ((.at 3 [5]), (.at 0 [])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }] }
/-- `spool.truncate`: the opposite of `_ > _` -/
theorem spoolTruncate_wrong2 : Refuted (truncate_only tW) (fun a => spoolTruncate (deny "_ > _" tW) a.1 a.2) :=
  bad truncate_only tW, ((.at 3 [4]), (.at 3 [3])), { tape := [{ o := (.at 3 [0]) }, {}, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `spool.truncate`: without `_.rollover()` -/
theorem spoolTruncate_wrong3 : Refuted (truncate_only tW) (fun a => spoolTruncate (skip "_.rollover()" tW) a.1 a.2) :=
  bad truncate_only tW, ((.at 3 [5]), (.at 3 [3])), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }] }
/-- `spool.truncate`: the arguments of `_.truncate(_)` the other way round -/
theorem spoolTruncate_wrong4 : Refuted (truncate_only tW) (fun a => spoolTruncate (turn "_.truncate(_)" tW) a.1 a.2) :=
  bad truncate_only tW, ((.at 3 [3]), (.at 3 [2])), { tape := [{ o := (.at 3 [4]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `spool.write`: without `_._check(_)` -/
theorem spoolWrite_wrong1 : Refuted (write_only tW) (fun a => spoolWrite (skip "_._check(_)" tW) a.1 a.2) :=
  bad write_only tW, ((.at 3 [3]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `spool.write`: without `_.write(_)` -/
theorem spoolWrite_wrong2 : Refuted (write_only tW) (fun a => spoolWrite (skip "_.write(_)" tW) a.1 a.2) :=
  bad write_only tW, ((.at 3 [3]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `spool.write`: `_.rollover()` in place of `_._check(_)` -/
theorem spoolWrite_wrong3 : Refuted (write_only tW) (fun a => spoolWrite (swap "_._check(_)" "_.rollover()" tW) a.1 a.2) :=
  bad write_only tW, ((.at 3 [3]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `spool.write`: the arguments of `_.write(_)` the other way round -/
theorem spoolWrite_wrong4 : Refuted (write_only tW) (fun a => spoolWrite (turn "_.write(_)" tW) a.1 a.2) :=
  bad write_only tW, ((.at 3 [3]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `spool.writelines`: the opposite of every truth -/
theorem spoolWritelines_wrong1 : Refuted (lines_only tW 10) (fun a => spoolWritelines (denyAll tW) 10 a.1 a.2) :=
  bad lines_only tW 10, ((.at 3 [1]), (.at 3 [0])), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [3]) }, { b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `spool.writelines`: the opposite of `_ == _` -/
theorem spoolWritelines_wrong2 : Refuted (lines_only tW 10) (fun a => spoolWritelines (deny "_ == _" tW) 10 a.1 a.2) :=
  bad lines_only tW 10, ((.at 3 [0]), (.at 3 [4])), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `spool.writelines`: without `_.write(_)` -/
theorem spoolWritelines_wrong3 : Refuted (lines_only tW 10) (fun a => spoolWritelines (skip "_.write(_)" tW) 10 a.1 a.2) :=
  bad lines_only tW 10, ((.at 3 [4]), (.at 3 [4])), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [1]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]), stop := false }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, {}, {}] }
/-- `spool.writelines`: without `_.writelines(_)` -/
theorem spoolWritelines_wrong4 : Refuted (lines_only tW 10) (fun a => spoolWritelines (skip "_.writelines(_)" tW) 10 a.1 a.2) :=
  bad lines_only tW 10, ((.at 3 [0]), (.at 3 [4])), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `spool.writelines`: 1 in place of 0 -/
theorem spoolWritelines_wrong5 : Refuted (lines_only tW 10) (fun a => spoolWritelines (int' 0 1 tW) 10 a.1 a.2) :=
  bad lines_only tW 10, ((.at 3 [0]), (.at 3 [4])), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `dir.__init__`: without `name` -/
theorem dirInit_wrong1 : Refuted (dirInit_only tW) (fun a => dirInit (skip "name" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirInit_only tW, ((.at 3 [4]), (.at 3 [3]), (.at 3 [4]), (.at 3 [3]), (.at 3 [1]), (.at 3 [4])), { tape := [{ o := (.at 3 [2]) }, { raise := some (errV "OSError" 1) }] }
/-- `dir.__init__`: without `_finalizer` -/
theorem dirInit_wrong2 : Refuted (dirInit_only tW) (fun a => dirInit (skip "_finalizer" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirInit_only tW, ((.at 3 [2]), (.at 3 [1]), (.at 3 [5]), (.at 3 [0]), (.at 3 [0]), (.at 3 [4])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }] }
/-- `dir.__init__`: the arguments of `mkdtemp(_, _, _)` the other way round -/
theorem dirInit_wrong3 : Refuted (dirInit_only tW) (fun a => dirInit (turn "mkdtemp(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirInit_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 3 [0]), (.at 3 [1]), (.at 3 [0]), (.at 3 [5])), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `dir.__init__`: without `_delete` -/
theorem dirInit_wrong4 : Refuted (dirInit_only tW) (fun a => dirInit (skip "_delete" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirInit_only tW, ((.at 3 [0]), (.at 3 [1]), (.at 3 [2]), (.at 3 [0]), (.at 3 [3]), (.at 3 [3])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { raise := some (errV "OSError" 2) }] }
/-- `dir.__init__`: without `_ignore_cleanup_errors` -/
theorem dirInit_wrong5 : Refuted (dirInit_only tW) (fun a => dirInit (skip "_ignore_cleanup_errors" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirInit_only tW, ((.at 3 [0]), (.at 3 [4]), (.at 3 [1]), (.at 3 [4]), (.at 3 [1]), (.at 3 [5])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { raise := some (errV "OSError" 1) }] }
/-- `dir._rmtree`: None is an object as any other -/
theorem dirRmtree_wrong1 : Refuted (dirRmtree_only tW) (fun a => dirRmtree (noNone tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirRmtree_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [1]) }] }
/-- `dir._rmtree`: without `_shutil.rmtree(_, onexc=_, dir_fd=_, _onexc_kwargs=_)` -/
theorem dirRmtree_wrong2 : Refuted (dirRmtree_only tW) (fun a => dirRmtree (skip "_shutil.rmtree(_, onexc=_, dir_fd=_, _onexc_kwargs=_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirRmtree_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [1]) }] }
/-- `dir._rmtree`: `onerror` in place of `onexc` -/
theorem dirRmtree_wrong3 : Refuted (dirRmtree_only tW) (fun a => dirRmtree (swap "onexc" "onerror" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirRmtree_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [1]) }] }
/-- `dir._rmtree`: without the further arguments of onexc -/
theorem dirRmtree_wrong4 : Refuted (dirRmtree_only tW) (fun a => dirRmtree ({ tW with bool := fun b => tW.bool !b }) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad dirRmtree_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 3 [1]) }] }
/-- `dir.onexc`: no `except FileNotFoundError` -/
theorem dirOnexc_wrong1 : Refuted (onexc_only tW) (fun a => onexc (lose "FileNotFoundError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [3]), (.at 3 [3]), (.at 3 [3]), (.at 3 [2]), (.at 3 [4])⟩, (.at 3 [2]), (.at 3 [2]), (.at 0 []), (.at 0 [])), { tape := [{ o := (errV "OSError" 1) }, { b := true }, {}, { i := 5 }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, {}, { o := (.at 3 [3]) }, { raise := some (errV "PermissionError" 0) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { b := true }, { raise := some (errV "FileNotFoundError" 1) }] }
/-- `dir.onexc`: no `except OSError` -/
theorem dirOnexc_wrong2 : Refuted (onexc_only tW) (fun a => onexc (lose "OSError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [0]), (.at 3 [3]), (.at 3 [5]), (.at 3 [5]), (.at 3 [0])⟩, (.at 3 [2]), (.at 3 [1]), (.at 3 [2]), (.at 0 [])), { tape := [{ o := (errV "OSError" 1) }, { b := true }, {}, {}, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { raise := some (errV "IsADirectoryError" 1) }, {}] }
/-- `dir.onexc`: no `except PermissionError` -/
theorem dirOnexc_wrong3 : Refuted (onexc_only tW) (fun a => onexc (lose "PermissionError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [1]), (.at 3 [5]), (.at 3 [5]), (.at 3 [2]), (.at 3 [4])⟩, (.at 3 [2]), (.at 3 [3]), (.at 0 []), (.at 0 [])), { tape := [{ o := (errV "OSError" 1) }, { b := true }, {}, { i := 5 }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { raise := some (errV "PermissionError" 1) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 1) }, {}] }
/-- `dir.onexc`: no `except IsADirectoryError` -/
theorem dirOnexc_wrong4 : Refuted (onexc_only tW) (fun a => onexc (lose "IsADirectoryError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [4]), (.at 3 [0]), (.at 3 [1]), (.at 3 [0]), (.at 3 [1])⟩, (.at 3 [0]), (.at 3 [1]), (.at 0 []), (.at 0 [])), { tape := [{ o := (errV "OSError" 1) }, { b := true }, {}, { i := 1 }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, {}, { o := (.at 3 [0]) }, { raise := some (errV "IsADirectoryError" 0) }, { b := true }, { o := (.at 3 [0]) }] }
/-- `dir.onexc`: the opposite of `_ == _` -/
theorem dirOnexc_wrong5 : Refuted (onexc_only tW) (fun a => onexc (deny "_ == _" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [0]), (.at 3 [1]), (.at 3 [2]), (.at 3 [3]), (.at 3 [0])⟩, (.at 3 [4]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 0 []) }, { b := true }, { b := true }, { b := true }, { b := true }] }
/-- `dir.onexc`: the opposite of `_ != _` -/
theorem dirOnexc_wrong6 : Refuted (onexc_only tW) (fun a => onexc (deny "_ != _" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [5]), (.at 3 [0]), (.at 3 [1]), (.at 3 [4]), (.at 3 [5])⟩, (.at 3 [4]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 0 []) }, { b := true }, {}, { i := 1 }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `dir.onexc`: follows a junction -/
theorem dirOnexc_wrong7 : Refuted (onexc_only tW) (fun a => onexc (skip "_os.path.isjunction(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [1]), (.at 3 [5]), (.at 3 [5]), (.at 3 [2]), (.at 3 [4])⟩, (.at 3 [2]), (.at 3 [3]), (.at 0 []), (.at 0 [])), { tape := [{ o := (errV "OSError" 1) }, { b := true }, {}, { i := 5 }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { raise := some (errV "PermissionError" 1) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 1) }, {}] }
/-- `dir.onexc`: without `_resetperms_at(_, _, _)` -/
theorem dirOnexc_wrong8 : Refuted (onexc_only tW) (fun a => onexc (skip "_resetperms_at(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [5]), (.at 3 [0]), (.at 3 [1]), (.at 3 [4]), (.at 3 [5])⟩, (.at 3 [4]), (.at 3 [5]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 0 []) }, { b := true }, {}, { i := 1 }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `dir.onexc`: the opposite of `_rmtree_use_dir_fd` -/
theorem dirOnexc_wrong9 : Refuted (onexc_only tW) (fun a => onexc (deny "_rmtree_use_dir_fd" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [1]), (.at 3 [3]), (.at 3 [5]), (.at 3 [1]), (.at 3 [5])⟩, (.at 3 [1]), (.at 3 [4]), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 0 []) }, { b := true }, {}, { i := 1 }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}, {}, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `dir.onexc`: the opposite of every truth -/
theorem dirOnexc_wrong10 : Refuted (onexc_only tW) (fun a => onexc (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [0]), (.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 3 [4])⟩, (.at 3 [2]), (.at 3 [3]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 0 []) }, {}, {}, { b := true }] }
/-- `dir.onexc`: None is an object as any other -/
theorem dirOnexc_wrong11 : Refuted (onexc_only tW) (fun a => onexc (noNone tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad onexc_only tW, (⟨(.at 3 [3]), (.at 3 [0]), (.at 3 [4]), (.at 3 [5]), (.at 3 [2])⟩, (.at 3 [2]), (.at 3 [3]), (.at 0 []), (.at 0 [])), { tape := [{ o := (.at 0 []) }, {}, {}, {}] }
/-- `dir._cleanup`: the opposite of every truth -/
theorem dirClean_wrong1 : Refuted (clean_only tW) (fun a => dirCleanup_ (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad clean_only tW, ((.at 3 [2]), (.at 3 [3]), (.at 3 [0]), (.at 3 [2]), (.at 3 [4])), { tape := [{}] }
/-- `dir._cleanup`: without `_._rmtree(_, ignore_errors=_)` -/
theorem dirClean_wrong2 : Refuted (clean_only tW) (fun a => dirCleanup_ (skip "_._rmtree(_, ignore_errors=_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad clean_only tW, ((.at 3 [4]), (.at 3 [5]), (.at 3 [5]), (.at 3 [4]), (.at 3 [4])), { tape := [{ b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }] }
/-- `dir._cleanup`: without `_warnings.warn(_, _)` -/
theorem dirClean_wrong3 : Refuted (clean_only tW) (fun a => dirCleanup_ (skip "_warnings.warn(_, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad clean_only tW, ((.at 3 [4]), (.at 3 [5]), (.at 3 [5]), (.at 3 [4]), (.at 3 [4])), { tape := [{ b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }] }
/-- `dir._cleanup`: the arguments of `_warnings.warn(_, _)` the other way round -/
theorem dirClean_wrong4 : Refuted (clean_only tW) (fun a => dirCleanup_ (turn "_warnings.warn(_, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad clean_only tW, ((.at 3 [4]), (.at 3 [5]), (.at 3 [5]), (.at 3 [4]), (.at 3 [4])), { tape := [{ b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }] }
/-- `dir.__repr__`: `__qualname__` in place of `__name__` -/
theorem dirRepr_wrong1 : Refuted (dirRepr_only tW) (fun a => dirRepr (swap "__name__" "__qualname__" tW) a) :=
  bad dirRepr_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, {}, {}] }
/-- `dir.__repr__`: the name of the object -/
theorem dirRepr_wrong2 : Refuted (dirRepr_only tW) (fun a => dirRepr (skip1 "__class__" tW) a) :=
  bad dirRepr_only tW, (.at 3 [0]), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `dir.__repr__`: `_name` in place of `name` -/
theorem dirRepr_wrong3 : Refuted (dirRepr_only tW) (fun a => dirRepr (swap "name" "_name" tW) a) :=
  bad dirRepr_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, {}, {}] }
/-- `dir.__enter__`: the object itself -/
theorem dirEnter_wrong1 : Refuted (dirEnter_only tW) (fun a => dirEnter (skip1 "name" tW) a) :=
  bad dirEnter_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [2]) }] }
/-- `dir.__enter__`: `_name` in place of `name` -/
theorem dirEnter_wrong2 : Refuted (dirEnter_only tW) (fun a => dirEnter (swap "name" "_name" tW) a) :=
  bad dirEnter_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [2]) }] }
/-- `dir.__enter__`: None -/
theorem dirEnter_wrong3 : Refuted (dirEnter_only tW) (fun a => dirEnter ({ tW with attr := fun _ _ => return tW.none }) a) :=
  bad dirEnter_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [2]) }] }
/-- `dir.__exit__`: the opposite of every truth -/
theorem dirExit_wrong1 : Refuted (dirExit_only tW) (fun a => dirExit (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad dirExit_only tW, ((.at 3 [5]), (.at 3 [1]), (.at 3 [4]), (.at 3 [2])), { tape := [{ o := (.at 3 [3]) }, {}] }
/-- `dir.__exit__`: without `_.cleanup()` -/
theorem dirExit_wrong2 : Refuted (dirExit_only tW) (fun a => dirExit (skip "_.cleanup()" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad dirExit_only tW, ((.at 3 [2]), (.at 3 [4]), (.at 3 [3]), (.at 3 [4])), { tape := [{ o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [4]) }] }
/-- `dir.__exit__`: `_ignore_cleanup_errors` in place of `_delete` -/
theorem dirExit_wrong3 : Refuted (dirExit_only tW) (fun a => dirExit (swap "_delete" "_ignore_cleanup_errors" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad dirExit_only tW, ((.at 3 [5]), (.at 3 [1]), (.at 3 [4]), (.at 3 [2])), { tape := [{ o := (.at 3 [3]) }, {}] }
/-- `dir.cleanup`: the opposite of every truth -/
theorem dirCleanup_wrong1 : Refuted (dirCleanup_only tW) (fun a => dirCleanup (denyAll tW) a) :=
  bad dirCleanup_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 0 []) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, {}] }
/-- `dir.cleanup`: the finalizer stays -/
theorem dirCleanup_wrong2 : Refuted (dirCleanup_only tW) (fun a => dirCleanup (skip "_.detach()" tW) a) :=
  bad dirCleanup_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [5]) }, { raise := some (errV "OSError" 1) }] }
/-- `dir.cleanup`: without `_os.path.exists(_)` -/
theorem dirCleanup_wrong3 : Refuted (dirCleanup_only tW) (fun a => dirCleanup (skip "_os.path.exists(_)" tW) a) :=
  bad dirCleanup_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 0 []) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, {}] }
/-- `dir.cleanup`: without `_._rmtree(_, ignore_errors=_)` -/
theorem dirCleanup_wrong4 : Refuted (dirCleanup_only tW) (fun a => dirCleanup (skip "_._rmtree(_, ignore_errors=_)" tW) a) :=
  bad dirCleanup_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }] }
/-- `dir.cleanup`: `_delete` in place of `_ignore_cleanup_errors` -/
theorem dirCleanup_wrong5 : Refuted (dirCleanup_only tW) (fun a => dirCleanup (swap "_ignore_cleanup_errors" "_delete" tW) a) :=
  bad dirCleanup_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }] }
end PyLean.TextLibs.Tf
