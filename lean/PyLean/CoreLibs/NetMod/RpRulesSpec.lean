import PyLean.CoreLibs.NetMod.RpRules

/-! Lib/urllib/robotparser.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `RuleLine.__init__`: An empty path that is disallowed is allowed. Several '*' become one, and '$' with what of '$' and '*' is behind it one '$'; the path is normalized. `fullmatch` is whether it ends with '$', which is taken off; a '$' that is left is a ValueError, before `matcher`, `path` and `allowance` are set. With a '*' `matcher` is `fullmatch` or `match` of the translated pattern, with DOTALL; else None. -/
def RuleInitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let path := a.2.1;
  let allowance := a.2.2;
  Join (fun (r1 : O) s =>
    let allowance := r1;
    after x2 := W.call "re.sub(_, _, _)" [(W.s "[*]{2,}"), (W.s "*"), path];
    let path := x2;
    after x3 := W.call "re.sub(_, _, _)" [(W.s "[$][$*]+"), (W.s "$"), path];
    let path := x3;
    after x4 := W.call "normalize_pattern(_)" [path];
    let path := x4;
    after x5 := W.call "_.endswith(_)" [path, (W.s "$")];
    put "fullmatch" self x5;
    after x6 := W.call "_.rstrip(_)" [path, (W.s "$")];
    let path := x6;
    after c7 := W.test "_ in _" [(W.s "$"), path];
    if c7 = true then
      h (W.exc "ValueError" [(W.s "$ not at the end of path")]) s
    else
      put "matcher" self W.none;
      Join (fun (r8 : Unit) s =>
        put "path" self path;
        put "allowance" self allowance;
        gives W.none) fun k =>
        after c9 := W.test "_ in _" [(W.s "*"), path];
        if c9 = true then
          after x10 := W.call "translate_pattern(_)" [path];
          after x11 := W.call "re.compile(_, _)" [x10, (W.glob "re.DOTALL")];
          let pattern := x11;
          Join (fun (r12 : Unit) s =>
            k () s) fun k =>
            after x13 := W.attr "fullmatch" self;
            after c14 := W.truth x13;
            if c14 = true then
              after x15 := W.attr "fullmatch" pattern;
              put "matcher" self x15;
              k () s
            else
              after x16 := W.attr "match" pattern;
              put "matcher" self x16;
              k () s
        else
          k () s) fun k =>
    Join (fun (b17 : Bool) s =>
      if b17 = true then
        let allowance := (W.bool true);
        k allowance s
      else
        k allowance s) fun k =>
      after c18 := W.test "_ == _" [path, (W.s "")];
      if c18 = true then
        after c19 := W.truth allowance;
        k (!c19) s
      else
        k false s
theorem ruleInit_only : Only (fun a s R => RuleInitIs W a s (Ret R) (Err R)) (ruleInit W) := by same_n ruleInit RuleInitIs

/-- `RuleLine.applies_to`: One more than the length of the match, 0 without one: with a `matcher` its match and `m.end()`; else with `fullmatch` whether the name is the path; else whether it starts with the path. -/
def RuleAppliesToIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2;
  Join (fun (r1 : Unit ⊕ O) s =>
    SumE r1 (fun v2 s =>
      gives (W.int 0)) (fun v3 s =>
      gives v3) s) fun k =>
    after x4 := W.attr "matcher" self;
    if (!W.isNone x4) = true then
      after x5 := W.call "_.matcher(_)" [self, filename];
      let m := x5;
      after c6 := W.truth m;
      if c6 = true then
        after x7 := W.call "_.end()" [m];
        after x8 := W.call "_ + _" [x7, (W.int 1)];
        k (.inr x8) s
      else
        k (.inl ()) s
    else
      Join (fun (r9 : Unit ⊕ O) s =>
        SumE r9 (fun v10 s =>
          k (.inl ()) s) (fun v11 s =>
          k (.inr v11) s) s) fun k =>
        after x12 := W.attr "fullmatch" self;
        after c13 := W.truth x12;
        if c13 = true then
          after x15 := W.attr "path" self;
          after c14 := W.test "_ == _" [filename, x15];
          if c14 = true then
            after x16 := W.attr "path" self;
            after x17 := W.call "len(_)" [x16];
            after x18 := W.call "_ + _" [x17, (W.int 1)];
            k (.inr x18) s
          else
            k (.inl ()) s
        else
          after x19 := W.attr "path" self;
          after x20 := W.call "_.startswith(_)" [filename, x19];
          after c21 := W.truth x20;
          if c21 = true then
            after x22 := W.attr "path" self;
            after x23 := W.call "len(_)" [x22];
            after x24 := W.call "_ + _" [x23, (W.int 1)];
            k (.inr x24) s
          else
            k (.inl ()) s
theorem ruleAppliesTo_only : Only (fun a s R => RuleAppliesToIs W a s (Ret R) (Err R)) (ruleAppliesTo W) := by same_n ruleAppliesTo RuleAppliesToIs

/-- `RuleLine.__str__`: 'Allow' or 'Disallow', ': ', the path, and '$' if `fullmatch`. -/
def RuleStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  Join (fun (x1 : O) s =>
    after x2 := W.call "_ + _" [x1, (W.s ": ")];
    after x3 := W.attr "path" self;
    after x4 := W.call "_ + _" [x2, x3];
    Join (fun (x5 : O) s =>
      after x6 := W.call "_ + _" [x4, x5];
      gives x6) fun k =>
      after x7 := W.attr "fullmatch" self;
      after c8 := W.truth x7;
      if c8 = true then
        k (W.s "$") s
      else
        k (W.s "") s) fun k =>
    after x9 := W.attr "allowance" self;
    after c10 := W.truth x9;
    if c10 = true then
      k (W.s "Allow") s
    else
      k (W.s "Disallow") s
theorem ruleStr_only : Only (fun a s R => RuleStrIs W a s (Ret R) (Err R)) (ruleStr W) := by same_n ruleStr RuleStrIs

/-- `Entry.__init__`: New lists `useragents` and `rulelines`; `delay` and `req_rate` None. -/
def EntryInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "[]" [];
  put "useragents" self x1;
  after x2 := W.call "[]" [];
  put "rulelines" self x2;
  put "delay" self W.none;
  put "req_rate" self W.none;
  gives W.none
theorem entryInit_only : Only (fun a s R => EntryInitIs W a s (Ret R) (Err R)) (entryInit W) := by same_n entryInit EntryInitIs

/-- `Entry.__str__`: '' without agents. Else a line for each agent, for the delay and for the rate if they are not None, and for each rule, or 'Allow:' without a rule. -/
def EntryStrIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "useragents" self;
  after c2 := W.truth x1;
  if (!c2) = true then
    gives (W.s "")
  else
    after x3 := W.call "[]" [];
    let ret := x3;
    after x4 := W.attr "useragents" self;
    Join (fun (r6 : Unit) s =>
      Join (fun (r7 : Unit) s =>
        Join (fun (r8 : Unit) s =>
          Join (fun (r9 : Unit) s =>
            after x10 := W.call "'\\n'.join(_)" [ret];
            gives x10) fun k =>
            after x11 := W.attr "rulelines" self;
            after c12 := W.truth x11;
            if c12 = true then
              after x13 := W.attr "rulelines" self;
              after x14 := W.call "map(_, _)" [(W.glob "str"), x13];
              then! W.call "_.extend(_)" [ret, x14];
              k () s
            else
              then! W.call "_.append(_)" [ret, (W.s "Allow:")];
              k () s) fun k =>
          after x15 := W.attr "req_rate" self;
          if (!W.isNone x15) = true then
            after x16 := W.attr "req_rate" self;
            let rate := x16;
            after x17 := W.attr "requests" rate;
            after x18 := W.attr "seconds" rate;
            after x19 := W.call "f'Request-rate: {_}/{_}'" [x17, x18];
            then! W.call "_.append(_)" [ret, x19];
            k () s
          else
            k () s) fun k =>
        after x20 := W.attr "delay" self;
        if (!W.isNone x20) = true then
          after x21 := W.attr "delay" self;
          after x22 := W.call "f'Crawl-delay: {_}'" [x21];
          then! W.call "_.append(_)" [ret, x22];
          k () s
        else
          k () s) fun k =>
      OverE W h n x4 () (fun (st : Unit) i5 s k =>
        let agent := i5;
        after x23 := W.call "f'User-agent: {_}'" [agent];
        then! W.call "_.append(_)" [ret, x23];
        k (.inl ()) s) (fun st => st) s k
theorem entryStr_only (n : Nat) : Only (fun a s R => EntryStrIs W n a s (Ret R) (Err R)) (entryStr W n) := by same_n entryStr EntryStrIs

/-- `Entry.applies_to`: For None whether '*' is in `useragents`. Else whether one of them that is not '*', in lower case, is in the name up to its first '/', in lower case. -/
def EntryAppliesToIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let useragent := a.2;
  if (W.isNone useragent) = true then
    after x2 := W.attr "useragents" self;
    after c1 := W.test "_ in _" [(W.s "*"), x2];
    gives (W.bool c1)
  else
    after x3 := W.call "_.split(_)" [useragent, (W.s "/")];
    after x4 := W.call "_[_]" [x3, (W.int 0)];
    after x5 := W.call "_.lower()" [x4];
    let useragent := x5;
    after x6 := W.attr "useragents" self;
    Join (fun (r8 : Unit ⊕ O) s =>
      SumE r8 (fun v9 s =>
        gives (W.bool false)) (fun v10 s =>
        gives v10) s) fun k =>
      OverE W h n x6 () (fun (st : Unit) i7 s k =>
        let agent := i7;
        Join (fun (r11 : O ⊕ O) s =>
          SumE r11 (fun v12 s =>
            let agent := v12;
            k (.inl ()) s) (fun v13 s =>
            k (.inr (.inr v13)) s) s) fun k =>
          after c14 := W.test "_ != _" [agent, (W.s "*")];
          if c14 = true then
            after x15 := W.call "_.lower()" [agent];
            let agent := x15;
            after c16 := W.test "_ in _" [agent, useragent];
            if c16 = true then
              k (.inr (W.bool true)) s
            else
              k (.inl agent) s
          else
            k (.inl agent) s) (fun st => (.inl st)) s k
theorem entryAppliesTo_only (n : Nat) : Only (fun a s R => EntryAppliesToIs W n a s (Ret R) (Err R)) (entryAppliesTo W n) := by same_n entryAppliesTo EntryAppliesToIs

/-- `Entry.allowance`: Of the rules that apply, with the number that `applies_to` gives, the one with the greatest number decides, and of several with that number any that allows; True without one. -/
def EntryAllowanceIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2;
  let best_match := (W.int (-1));
  let allowance := (W.bool true);
  after x1 := W.attr "rulelines" self;
  Join (fun (r3 : O × O) s =>
    let best_match := r3.1;
    let allowance := r3.2;
    gives allowance) fun k =>
    OverE W h n x1 (best_match, allowance) (fun (st : O × O) i2 s k =>
      let best_match := st.1;
      let allowance := st.2;
      let line := i2;
      after x4 := W.call "_.applies_to(_)" [line, filename];
      let m := x4;
      Join (fun (r5 : O × O) s =>
        let best_match := r5.1;
        let allowance := r5.2;
        k (.inl (best_match, allowance)) s) fun k =>
        after c6 := W.truth m;
        if c6 = true then
          Join (fun (r7 : O × O) s =>
            let best_match := r7.1;
            let allowance := r7.2;
            k (best_match, allowance) s) fun k =>
            after c8 := W.test "_ > _" [m, best_match];
            if c8 = true then
              let best_match := m;
              after x9 := W.attr "allowance" line;
              let allowance := x9;
              k (best_match, allowance) s
            else
              Join (fun (r10 : O) s =>
                let allowance := r10;
                k (best_match, allowance) s) fun k =>
                Join (fun (b11 : Bool) s =>
                  if b11 = true then
                    after x12 := W.attr "allowance" line;
                    let allowance := x12;
                    k allowance s
                  else
                    k allowance s) fun k =>
                  after c13 := W.test "_ == _" [m, best_match];
                  if c13 = true then
                    after c14 := W.truth allowance;
                    k (!c14) s
                  else
                    k false s
        else
          k (best_match, allowance) s) (fun st => st) s k
theorem entryAllowance_only (n : Nat) : Only (fun a s R => EntryAllowanceIs W n a s (Ret R) (Err R)) (entryAllowance W n) := by same_n entryAllowance EntryAllowanceIs

/-- `normalize`: `path` unquoted and quoted again, both with surrogateescape. -/
def RpNormalizeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let path := a;
  after x1 := W.call "urllib.parse.unquote(_, errors=_)" [path, (W.s "surrogateescape")];
  let unquoted := x1;
  after x2 := W.call "urllib.parse.quote(_, errors=_)" [unquoted, (W.s "surrogateescape")];
  gives x2
theorem rpNormalize_only : Only (fun a s R => RpNormalizeIs W a s (Ret R) (Err R)) (rpNormalize W) := by same_n rpNormalize RpNormalizeIs

/-- `normalize_uri`: The part before the first '?' is normalized; after it, if there is a '?', each piece without '=' and '&'. -/
def RpNormalizeUriIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let path := a;
  after x1 := W.call "_.partition(_)" [path, (W.s "?")];
  after l2 := unp W 3 x1;
  let path := l2.getD 0 W.none;
  let sep := l2.getD 1 W.none;
  let query := l2.getD 2 W.none;
  after x3 := W.call "normalize(_)" [path];
  let path := x3;
  Join (fun (r4 : O) s =>
    let path := r4;
    gives path) fun k =>
    after c5 := W.truth sep;
    if c5 = true then
      after x6 := W.call "re.sub(_, _, _)" [(W.s "[^=&]+"), (W.clo "lambda m: normalize(m[0])" []), query];
      let query := x6;
      after x7 := W.call "_ + _" [(W.s "?"), query];
      after x8 := W.call "_ += _" [path, x7];
      let path := x8;
      k path s
    else
      k path s
theorem rpNormalizeUri_only : Only (fun a s R => RpNormalizeUriIs W a s (Ret R) (Err R)) (rpNormalizeUri W) := by same_n rpNormalizeUri RpNormalizeUriIs

/-- `normalize_pattern`: As `normalize_uri`, but '*' and '$' are kept: each piece without them is normalized, in the query also without '=' and '&'. -/
def RpNormalizePatternIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let path := a;
  after x1 := W.call "_.partition(_)" [path, (W.s "?")];
  after l2 := unp W 3 x1;
  let path := l2.getD 0 W.none;
  let sep := l2.getD 1 W.none;
  let query := l2.getD 2 W.none;
  after x3 := W.call "re.sub(_, _, _)" [(W.s "[^*$]+"), (W.clo "lambda m: normalize(m[0])" []), path];
  let path := x3;
  Join (fun (r4 : O) s =>
    let path := r4;
    gives path) fun k =>
    after c5 := W.truth sep;
    if c5 = true then
      after x6 := W.call "re.sub(_, _, _)" [(W.s "[^=&*$]+"), (W.clo "lambda m: normalize(m[0])" []), query];
      let query := x6;
      after x7 := W.call "_ + _" [(W.s "?"), query];
      after x8 := W.call "_ += _" [path, x7];
      let path := x8;
      k path s
    else
      k path s
theorem rpNormalizePattern_only : Only (fun a s R => RpNormalizePatternIs W a s (Ret R) (Err R)) (rpNormalizePattern W) := by same_n rpNormalizePattern RpNormalizePatternIs

/-- `translate_pattern`: The pieces between '*', escaped: each inner one becomes `(?>.*?piece)`, the last `.*piece`; joined. -/
def RpTranslateIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let path := a;
  after x1 := W.call "_.split(_)" [path, (W.s "*")];
  after x2 := W.call "map(_, _)" [(W.glob "re.escape"), x1];
  after x3 := W.call "list(_)" [x2];
  let parts := x3;
  after x4 := W.call "len(_)" [parts];
  after x5 := W.call "_ - _" [x4, (W.int 1)];
  after x6 := W.call "range(_, _)" [(W.int 1), x5];
  Join (fun (r8 : Unit) s =>
    after x9 := W.call "_[_]" [parts, (W.int (-1))];
    after x10 := W.call "f'.*{_}'" [x9];
    then! W.call "_[_] = _" [parts, (W.int (-1)), x10];
    after x11 := W.call "''.join(_)" [parts];
    gives x11) fun k =>
    OverE W h n x6 () (fun (st : Unit) i7 s k =>
      let i := i7;
      after x12 := W.call "_[_]" [parts, i];
      after x13 := W.call "f'(?>.*?{_})'" [x12];
      then! W.call "_[_] = _" [parts, i, x13];
      k (.inl ()) s) (fun st => st) s k
theorem rpTranslate_only (n : Nat) : Only (fun a s R => RpTranslateIs W n a s (Ret R) (Err R)) (rpTranslate W n) := by same_n rpTranslate RpTranslateIs

/-- `merge_entries`: A new entry: the agents of `e1` that are in `e2`; the rules of `e1` and then of `e2`; `delay` and `req_rate` those of `e2`, or of `e1` if they are None. -/
def RpMergeIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let e1 := a.1;
  let e2 := a.2;
  after x1 := W.call "Entry()" [];
  let entry := x1;
  after x2 := W.attr "useragents" e2;
  after x3 := W.call "set(_)" [x2];
  after x4 := W.attr "__contains__" x3;
  after x5 := W.attr "useragents" e1;
  after x6 := W.call "filter(_, _)" [x4, x5];
  after x7 := W.call "list(_)" [x6];
  put "useragents" entry x7;
  after x8 := W.attr "rulelines" e1;
  after x9 := W.attr "rulelines" e2;
  after x10 := W.call "_ + _" [x8, x9];
  put "rulelines" entry x10;
  Join (fun (x11 : O) s =>
    put "delay" entry x11;
    Join (fun (x12 : O) s =>
      put "req_rate" entry x12;
      gives entry) fun k =>
      after x13 := W.attr "req_rate" e2;
      if (W.isNone x13) = true then
        after x14 := W.attr "req_rate" e1;
        k x14 s
      else
        after x15 := W.attr "req_rate" e2;
        k x15 s) fun k =>
    after x16 := W.attr "delay" e2;
    if (W.isNone x16) = true then
      after x17 := W.attr "delay" e1;
      k x17 s
    else
      after x18 := W.attr "delay" e2;
      k x18 s
theorem rpMerge_only : Only (fun a s R => RpMergeIs W a s (Ret R) (Err R)) (rpMerge W) := by same_n rpMerge RpMergeIs
end
end PyLean.CoreLibs.NetMod
