import PyLean.CoreLibs.NetMod.CjWords

/-! Lib/http/cookiejar.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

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

/-- `unmatched`: `match.string` without the span of group 0: what is before it and what is after it, joined. -/
def UnmatchedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let match' := a;
  after x1 := W.call "_.span(_)" [match', (W.int 0)];
  after l2 := unp W 2 x1;
  let start := l2.getD 0 W.none;
  let end' := l2.getD 1 W.none;
  after x3 := W.attr "string" match';
  after x4 := W.call "_[:_]" [x3, start];
  after x5 := W.attr "string" match';
  after x6 := W.call "_[_:]" [x5, end'];
  after x7 := W.call "_ + _" [x4, x6];
  gives x7
theorem unmatched_only : Only (fun a s R => UnmatchedIs W a s (Ret R) (Err R)) (unmatched W) := by same_n unmatched UnmatchedIs

/-- `split_header_words`: A str is an AssertionError. Each text is read until it is empty: a token is taken off, then a quoted value, whose escapes are resolved, or else a plain value without white space at its right, or else None is its value; the pair is kept. A comma ends the list of pairs, which is kept if it is not empty. Other junk is dropped; if none could be, it is an AssertionError with the text. The pairs that are left at the end of a text are kept if there are any. -/
def SplitHeaderWordsIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let header_values := a;
  after c1 := W.test "isinstance(_, str)" [header_values];
  if c1 = true then
    h (W.exc "AssertionError" []) s
  else
    after x2 := W.call "[]" [];
    let result := x2;
    Join (fun (r4 : Unit) s =>
      gives result) fun k =>
      OverE W h n header_values () (fun (st : Unit) i3 s k =>
        let text := i3;
        let orig_text := text;
        after x5 := W.call "[]" [];
        let pairs := x5;
        Join (fun (r6 : O × O × O × O × O × O × O) s =>
          let m := r6.1;
          let text := r6.2.1;
          let name := r6.2.2.1;
          let value := r6.2.2.2.1;
          let pairs := r6.2.2.2.2.1;
          let non_junk := r6.2.2.2.2.2.1;
          let nr_junk_chars := r6.2.2.2.2.2.2;
          Join (fun (r7 : Unit) s =>
            k (.inl ()) s) fun k =>
            after c8 := W.truth pairs;
            if c8 = true then
              then! W.call "_.append(_)" [result, pairs];
              k () s
            else
              k () s) fun k =>
          While W h (fun (st : O × O × O × O × O × O × O) s k =>
            let m := st.1;
            let text := st.2.1;
            let name := st.2.2.1;
            let value := st.2.2.2.1;
            let pairs := st.2.2.2.2.1;
            let non_junk := st.2.2.2.2.2.1;
            let nr_junk_chars := st.2.2.2.2.2.2;
            after c9 := W.truth text;
            if c9 = true then
              after x10 := W.call "HEADER_TOKEN_RE.search(_)" [text];
              let m := x10;
              Join (fun (r11 : O × O × O × O × O × O × O) s =>
                let text := r11.1;
                let name := r11.2.1;
                let m := r11.2.2.1;
                let value := r11.2.2.2.1;
                let pairs := r11.2.2.2.2.1;
                let non_junk := r11.2.2.2.2.2.1;
                let nr_junk_chars := r11.2.2.2.2.2.2;
                k (.inl (m, text, name, value, pairs, non_junk, nr_junk_chars)) s) fun k =>
                after c12 := W.truth m;
                if c12 = true then
                  after x13 := W.call "unmatched(_)" [m];
                  let text := x13;
                  after x14 := W.call "_.group(_)" [m, (W.int 1)];
                  let name := x14;
                  after x15 := W.call "HEADER_QUOTED_VALUE_RE.search(_)" [text];
                  let m := x15;
                  Join (fun (r16 : O × O × O) s =>
                    let text := r16.1;
                    let value := r16.2.1;
                    let m := r16.2.2;
                    then! W.call "_.append(_)" [pairs, (W.tup [name, value])];
                    k (text, name, m, value, pairs, non_junk, nr_junk_chars) s) fun k =>
                    after c17 := W.truth m;
                    if c17 = true then
                      after x18 := W.call "unmatched(_)" [m];
                      let text := x18;
                      after x19 := W.call "_.group(_)" [m, (W.int 1)];
                      let value := x19;
                      after x20 := W.call "HEADER_ESCAPE_RE.sub(_, _)" [(W.s "\\1"), value];
                      let value := x20;
                      k (text, value, m) s
                    else
                      after x21 := W.call "HEADER_VALUE_RE.search(_)" [text];
                      let m := x21;
                      Join (fun (r22 : O × O) s =>
                        let text := r22.1;
                        let value := r22.2;
                        k (text, value, m) s) fun k =>
                        after c23 := W.truth m;
                        if c23 = true then
                          after x24 := W.call "unmatched(_)" [m];
                          let text := x24;
                          after x25 := W.call "_.group(_)" [m, (W.int 1)];
                          let value := x25;
                          after x26 := W.call "_.rstrip()" [value];
                          let value := x26;
                          k (text, value) s
                        else
                          let value := W.none;
                          k (text, value) s
                else
                  Join (fun (r27 : O × O × O × O) s =>
                    let text := r27.1;
                    let pairs := r27.2.1;
                    let non_junk := r27.2.2.1;
                    let nr_junk_chars := r27.2.2.2;
                    k (text, name, m, value, pairs, non_junk, nr_junk_chars) s) fun k =>
                    after x28 := W.call "_.lstrip()" [text];
                    after x29 := W.call "_.startswith(_)" [x28, (W.s ",")];
                    after c30 := W.truth x29;
                    if c30 = true then
                      after x31 := W.call "_.lstrip()" [text];
                      after x32 := W.call "_[_:]" [x31, (W.int 1)];
                      let text := x32;
                      Join (fun (r33 : Unit) s =>
                        after x34 := W.call "[]" [];
                        let pairs := x34;
                        k (text, pairs, non_junk, nr_junk_chars) s) fun k =>
                        after c35 := W.truth pairs;
                        if c35 = true then
                          then! W.call "_.append(_)" [result, pairs];
                          k () s
                        else
                          k () s
                    else
                      after x36 := W.call "re.subn(_, _, _)" [(W.s "^[=\\s;]*"), (W.s ""), text];
                      after l37 := unp W 2 x36;
                      let non_junk := l37.getD 0 W.none;
                      let nr_junk_chars := l37.getD 1 W.none;
                      after c38 := W.test "_ > _" [nr_junk_chars, (W.int 0)];
                      if (!c38) = true then
                        after x39 := W.call "\"split_header_words bug: '%s', '%s', %s\" % (_, _, _)" [orig_text, text, pairs];
                        h (W.exc "AssertionError" [x39]) s
                      else
                        let text := non_junk;
                        k (text, pairs, non_junk, nr_junk_chars) s
            else
              k (.inr (m, text, name, value, pairs, non_junk, nr_junk_chars)) s) n (W.none, text, W.none, W.none, pairs, W.none, W.none) s k) (fun st => st) s k
theorem splitHeaderWords_only (n : Nat) : Only (fun a s R => SplitHeaderWordsIs W n a s (Ret R) (Err R)) (splitHeaderWords W n) := by same_n splitHeaderWords SplitHeaderWordsIs

/-- `join_header_words`: For each list its pairs: `k` alone for the value None, else `k=v`, where a `v` that is no match of HEADER_JOIN_TOKEN_RE is quoted, with a backslash before each quote and backslash. The parts of a list are joined with '; ', and lists that are not empty with ', '. -/
def JoinHeaderWordsIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let lists := a;
  after x1 := W.call "[]" [];
  let headers := x1;
  Join (fun (r3 : Unit) s =>
    after x4 := W.call "', '.join(_)" [headers];
    gives x4) fun k =>
    OverE W h n lists () (fun (st : Unit) i2 s k =>
      let pairs := i2;
      after x5 := W.call "[]" [];
      let attr := x5;
      Join (fun (r7 : O × O) s =>
        let k' := r7.1;
        let v := r7.2;
        Join (fun (r8 : Unit) s =>
          k (.inl ()) s) fun k =>
          after c9 := W.truth attr;
          if c9 = true then
            after x10 := W.call "'; '.join(_)" [attr];
            then! W.call "_.append(_)" [headers, x10];
            k () s
          else
            k () s) fun k =>
        OverE W h n pairs (W.none, W.none) (fun (st : O × O) i6 s k =>
          let k' := st.1;
          let v := st.2;
          after l11 := unp W 2 i6;
          let k' := l11.getD 0 W.none;
          let v := l11.getD 1 W.none;
          Join (fun (r12 : O × O) s =>
            let v := r12.1;
            let k' := r12.2;
            then! W.call "_.append(_)" [attr, k'];
            k (.inl (k', v)) s) fun k =>
            if (!W.isNone v) = true then
              Join (fun (r13 : O) s =>
                let v := r13;
                after x14 := W.call "'%s=%s' % (_, _)" [k', v];
                let k' := x14;
                k (v, k') s) fun k =>
                after x15 := W.call "HEADER_JOIN_TOKEN_RE.fullmatch(_)" [v];
                after c16 := W.truth x15;
                if (!c16) = true then
                  after x17 := W.call "HEADER_JOIN_ESCAPE_RE.sub(_, _)" [(W.s "\\\\\\1"), v];
                  let v := x17;
                  after x18 := W.call "'\"%s\"' % _" [v];
                  let v := x18;
                  k v s
                else
                  k v s
            else
              k (v, k') s) (fun st => st) s k) (fun st => st) s k
theorem joinHeaderWords_only (n : Nat) : Only (fun a s R => JoinHeaderWordsIs W n a s (Ret R) (Err R)) (joinHeaderWords W n) := by same_n joinHeaderWords JoinHeaderWordsIs

/-- `strip_quotes`: `text` without one quote at its start and one at its end, each by itself. -/
def StripQuotesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let text := a;
  Join (fun (r1 : O) s =>
    let text := r1;
    Join (fun (r2 : O) s =>
      let text := r2;
      gives text) fun k =>
      after x3 := W.call "_.endswith(_)" [text, (W.s "\"")];
      after c4 := W.truth x3;
      if c4 = true then
        after x5 := W.call "_[:_]" [text, (W.int (-1))];
        let text := x5;
        k text s
      else
        k text s) fun k =>
    after x6 := W.call "_.startswith(_)" [text, (W.s "\"")];
    after c7 := W.truth x6;
    if c7 = true then
      after x8 := W.call "_[_:]" [text, (W.int 1)];
      let text := x8;
      k text s
    else
      k text s
theorem stripQuotes_only : Only (fun a s R => StripQuotesIs W a s (Ret R) (Err R)) (stripQuotes W) := by same_n stripQuotes StripQuotesIs

/-- `parse_ns_headers`: For each header its parts between ';': the key and, after '=', the value, both stripped, None without '='. An empty key ends the header if it is the first part, and is left out else. After the first part a known name is made lower case; `version` loses its quotes and is noted; `expires` is the time by `http2time` of the value without quotes. Each pair is kept. A header with pairs gets ('version', '0') if it had none. -/
def ParseNsHeadersIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let ns_headers := a;
  let known_attrs := (W.tup [(W.s "expires"), (W.s "domain"), (W.s "path"), (W.s "secure"), (W.s "version"), (W.s "port"), (W.s "max-age")]);
  after x1 := W.call "[]" [];
  let result := x1;
  Join (fun (r3 : Unit) s =>
    gives result) fun k =>
    OverE W h n ns_headers () (fun (st : Unit) i2 s k =>
      let ns_header := i2;
      after x4 := W.call "[]" [];
      let pairs := x4;
      let version_set := (W.bool false);
      after x5 := W.call "_.split(_)" [ns_header, (W.s ";")];
      after x6 := W.call "enumerate(_)" [x5];
      Join (fun (r8 : O × O × O × O × O × O × O) s =>
        let ii := r8.1;
        let param := r8.2.1;
        let key := r8.2.2.1;
        let sep := r8.2.2.2.1;
        let val := r8.2.2.2.2.1;
        let lc := r8.2.2.2.2.2.1;
        let version_set := r8.2.2.2.2.2.2;
        Join (fun (r9 : Unit) s =>
          k (.inl ()) s) fun k =>
          after c10 := W.truth pairs;
          if c10 = true then
            Join (fun (r11 : Unit) s =>
              then! W.call "_.append(_)" [result, pairs];
              k () s) fun k =>
              after c12 := W.truth version_set;
              if (!c12) = true then
                then! W.call "_.append(_)" [pairs, (W.tup [(W.s "version"), (W.s "0")])];
                k () s
              else
                k () s
          else
            k () s) fun k =>
        OverE W h n x6 (W.none, W.none, W.none, W.none, W.none, W.none, version_set) (fun (st : O × O × O × O × O × O × O) i7 s k =>
          let ii := st.1;
          let param := st.2.1;
          let key := st.2.2.1;
          let sep := st.2.2.2.1;
          let val := st.2.2.2.2.1;
          let lc := st.2.2.2.2.2.1;
          let version_set := st.2.2.2.2.2.2;
          after l13 := unp W 2 i7;
          let ii := l13.getD 0 W.none;
          let param := l13.getD 1 W.none;
          after x14 := W.call "_.strip()" [param];
          let param := x14;
          after x15 := W.call "_.partition(_)" [param, (W.s "=")];
          after l16 := unp W 3 x15;
          let key := l16.getD 0 W.none;
          let sep := l16.getD 1 W.none;
          let val := l16.getD 2 W.none;
          after x17 := W.call "_.strip()" [key];
          let key := x17;
          after c18 := W.truth key;
          if (!c18) = true then
            after c19 := W.test "_ == _" [ii, (W.int 0)];
            if c19 = true then
              k (.inr (ii, param, key, sep, val, lc, version_set)) s
            else
              k (.inl (ii, param, key, sep, val, lc, version_set)) s
          else
            Join (fun (x20 : O) s =>
              let val := x20;
              Join (fun (r21 : O × O × O × O) s =>
                let lc := r21.1;
                let key := r21.2.1;
                let val := r21.2.2.1;
                let version_set := r21.2.2.2;
                then! W.call "_.append(_)" [pairs, (W.tup [key, val])];
                k (.inl (ii, param, key, sep, val, lc, version_set)) s) fun k =>
                after c22 := W.test "_ != _" [ii, (W.int 0)];
                if c22 = true then
                  after x23 := W.call "_.lower()" [key];
                  let lc := x23;
                  Join (fun (r24 : O) s =>
                    let key := r24;
                    Join (fun (r25 : O × O) s =>
                      let val := r25.1;
                      let version_set := r25.2;
                      k (lc, key, val, version_set) s) fun k =>
                      after c26 := W.test "_ == _" [key, (W.s "version")];
                      if c26 = true then
                        Join (fun (r27 : O) s =>
                          let val := r27;
                          let version_set := (W.bool true);
                          k (val, version_set) s) fun k =>
                          if (!W.isNone val) = true then
                            after x28 := W.call "strip_quotes(_)" [val];
                            let val := x28;
                            k val s
                          else
                            k val s
                      else
                        Join (fun (r29 : O) s =>
                          let val := r29;
                          k (val, version_set) s) fun k =>
                          after c30 := W.test "_ == _" [key, (W.s "expires")];
                          if c30 = true then
                            Join (fun (r31 : O) s =>
                              let val := r31;
                              k val s) fun k =>
                              if (!W.isNone val) = true then
                                after x32 := W.call "strip_quotes(_)" [val];
                                after x33 := W.call "http2time(_)" [x32];
                                let val := x33;
                                k val s
                              else
                                k val s
                          else
                            k val s) fun k =>
                    after c34 := W.test "_ in _" [lc, known_attrs];
                    if c34 = true then
                      let key := lc;
                      k key s
                    else
                      k key s
                else
                  k (lc, key, val, version_set) s) fun k =>
              after c35 := W.truth sep;
              if c35 = true then
                after x36 := W.call "_.strip()" [val];
                k x36 s
              else
                k W.none s) (fun st => st) s k) (fun st => st) s k
theorem parseNsHeaders_only (n : Nat) : Only (fun a s R => ParseNsHeadersIs W n a s (Ret R) (Err R)) (parseNsHeaders W n) := by same_n parseNsHeaders ParseNsHeadersIs

/-- `is_HDN`: False for a text that ends as an IPv4 address does (IPV4_RE), for '' and for one whose first or last character is '.'; else True. -/
def IsHDNIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let text := a;
  after x1 := W.call "IPV4_RE.search(_)" [text];
  after c2 := W.truth x1;
  if c2 = true then
    gives (W.bool false)
  else
    after c3 := W.test "_ == _" [text, (W.s "")];
    if c3 = true then
      gives (W.bool false)
    else
      Join (fun (b4 : Bool) s =>
        if b4 = true then
          gives (W.bool false)
        else
          gives (W.bool true)) fun k =>
        after x6 := W.call "_[_]" [text, (W.int 0)];
        after c5 := W.test "_ == _" [x6, (W.s ".")];
        if c5 = true then
          k true s
        else
          after x8 := W.call "_[_]" [text, (W.int (-1))];
          after c7 := W.test "_ == _" [x8, (W.s ".")];
          k c7 s
theorem isHDN_only : Only (fun a s R => IsHDNIs W a s (Ret R) (Err R)) (isHDN W) := by same_n isHDN IsHDNIs

/-- `domain_match`: Both in lower case. True if they are equal. Else False if A is no HDN; if B is not in A or is the start of it; if B does not start with '.'; if B without its first character is no HDN; else True. -/
def DomainMatchIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let A := a.1;
  let B := a.2;
  after x1 := W.call "_.lower()" [A];
  let A := x1;
  after x2 := W.call "_.lower()" [B];
  let B := x2;
  after c3 := W.test "_ == _" [A, B];
  if c3 = true then
    gives (W.bool true)
  else
    after x4 := W.call "is_HDN(_)" [A];
    after c5 := W.truth x4;
    if (!c5) = true then
      gives (W.bool false)
    else
      after x6 := W.call "_.rfind(_)" [A, B];
      let i := x6;
      Join (fun (b7 : Bool) s =>
        if b7 = true then
          gives (W.bool false)
        else
          after x8 := W.call "_.startswith(_)" [B, (W.s ".")];
          after c9 := W.truth x8;
          if (!c9) = true then
            gives (W.bool false)
          else
            after x10 := W.call "_[_:]" [B, (W.int 1)];
            after x11 := W.call "is_HDN(_)" [x10];
            after c12 := W.truth x11;
            if (!c12) = true then
              gives (W.bool false)
            else
              gives (W.bool true)) fun k =>
        after c13 := W.test "_ == _" [i, (W.int (-1))];
        if c13 = true then
          k true s
        else
          after c14 := W.test "_ == _" [i, (W.int 0)];
          k c14 s
theorem domainMatch_only : Only (fun a s R => DomainMatchIs W a s (Ret R) (Err R)) (domainMatch W) := by same_n domainMatch DomainMatchIs

/-- `liberal_is_HDN`: False if IPV4_RE finds something, else True. -/
def LiberalIsHDNIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let text := a;
  after x1 := W.call "IPV4_RE.search(_)" [text];
  after c2 := W.truth x1;
  if c2 = true then
    gives (W.bool false)
  else
    gives (W.bool true)
theorem liberalIsHDN_only : Only (fun a s R => LiberalIsHDNIs W a s (Ret R) (Err R)) (liberalIsHDN W) := by same_n liberalIsHDN LiberalIsHDNIs

/-- `user_domain_match`: Both in lower case. If one of them is no liberal HDN, whether they are equal. Else True if B starts with '.' and A ends with B, or if B does not and they are equal; else False. -/
def UserDomainMatchIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let A := a.1;
  let B := a.2;
  after x1 := W.call "_.lower()" [A];
  let A := x1;
  after x2 := W.call "_.lower()" [B];
  let B := x2;
  Join (fun (b3 : Bool) s =>
    if (!b3) = true then
      after c4 := W.test "_ == _" [A, B];
      if c4 = true then
        gives (W.bool true)
      else
        gives (W.bool false)
    else
      after x5 := W.call "_.startswith(_)" [B, (W.s ".")];
      let initial_dot := x5;
      Join (fun (b6 : Bool) s =>
        if b6 = true then
          gives (W.bool true)
        else
          Join (fun (b7 : Bool) s =>
            if b7 = true then
              gives (W.bool true)
            else
              gives (W.bool false)) fun k =>
            after c8 := W.truth initial_dot;
            if (!c8) = true then
              after c9 := W.test "_ == _" [A, B];
              k c9 s
            else
              k false s) fun k =>
        after c10 := W.truth initial_dot;
        if c10 = true then
          after x11 := W.call "_.endswith(_)" [A, B];
          after c12 := W.truth x11;
          k c12 s
        else
          k false s) fun k =>
    after x13 := W.call "liberal_is_HDN(_)" [A];
    after c14 := W.truth x13;
    if c14 = true then
      after x15 := W.call "liberal_is_HDN(_)" [B];
      after c16 := W.truth x15;
      k c16 s
    else
      k false s
theorem userDomainMatch_only : Only (fun a s R => UserDomainMatchIs W a s (Ret R) (Err R)) (userDomainMatch W) := by same_n userDomainMatch UserDomainMatchIs

/-- `request_host`: The network location of the full URL, or the header Host, '' if there is none, if that is ''; without a port at its end, in lower case. -/
def RequestHostIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let request := a;
  after x1 := W.call "_.get_full_url()" [request];
  let url := x1;
  after x2 := W.call "urllib.parse.urlparse(_)" [url];
  after x3 := W.call "_[_]" [x2, (W.int 1)];
  let host := x3;
  Join (fun (r4 : O) s =>
    let host := r4;
    after x5 := W.call "cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)];
    let host := x5;
    after x6 := W.call "_.lower()" [host];
    gives x6) fun k =>
    after c7 := W.test "_ == _" [host, (W.s "")];
    if c7 = true then
      after x8 := W.call "_.get_header(_, _)" [request, (W.s "Host"), (W.s "")];
      let host := x8;
      k host s
    else
      k host s
theorem requestHost_only : Only (fun a s R => RequestHostIs W a s (Ret R) (Err R)) (requestHost W) := by same_n requestHost RequestHostIs

/-- `eff_request_host`: The pair of `request_host(request)` and the same with '.local' added if there is no '.' in it. -/
def EffRequestHostIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let request := a;
  after x1 := W.call "request_host(_)" [request];
  let erhn := x1;
  let req_host := x1;
  Join (fun (r2 : O) s =>
    let erhn := r2;
    gives (W.tup [req_host, erhn])) fun k =>
    after c3 := W.test "_ in _" [(W.s "."), req_host];
    if (!c3) = true then
      after x4 := W.call "_ + _" [req_host, (W.s ".local")];
      let erhn := x4;
      k erhn s
    else
      k erhn s
theorem effRequestHost_only : Only (fun a s R => EffRequestHostIs W a s (Ret R) (Err R)) (effRequestHost W) := by same_n effRequestHost EffRequestHostIs

/-- `request_path`: The path of the full URL by `escape_path`, with '/' before it if it does not start with it. -/
def RequestPathIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let request := a;
  after x1 := W.call "_.get_full_url()" [request];
  let url := x1;
  after x2 := W.call "urllib.parse.urlsplit(_)" [url];
  let parts := x2;
  after x3 := W.attr "path" parts;
  after x4 := W.call "escape_path(_)" [x3];
  let path := x4;
  Join (fun (r5 : O) s =>
    let path := r5;
    gives path) fun k =>
    after x6 := W.call "_.startswith(_)" [path, (W.s "/")];
    after c7 := W.truth x6;
    if (!c7) = true then
      after x8 := W.call "_ + _" [(W.s "/"), path];
      let path := x8;
      k path s
    else
      k path s
theorem requestPath_only : Only (fun a s R => RequestPathIs W a s (Ret R) (Err R)) (requestPath W) := by same_n requestPath RequestPathIs

/-- `request_port`: What is after the first ':' of `request.host`, as a text, if `int()` takes it; None, after a debug line, if that is a ValueError; DEFAULT_HTTP_PORT without a ':'. -/
def RequestPortIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let request := a;
  after x1 := W.attr "host" request;
  let host := x1;
  after x2 := W.call "_.find(_)" [host, (W.s ":")];
  let i := x2;
  Join (fun (r3 : O ⊕ O) s =>
    SumE r3 (fun v4 s =>
      let port := v4;
      gives port) (fun v5 s =>
      gives v5) s) fun k =>
    after c6 := W.test "_ >= _" [i, (W.int 0)];
    if c6 = true then
      after x7 := W.call "_ + _" [i, (W.int 1)];
      after x8 := W.call "_[_:]" [host, x7];
      let port := x8;
      Join (fun (r9 : Unit ⊕ O) s =>
        SumE r9 (fun v10 s =>
          k (.inl port) s) (fun v11 s =>
          k (.inr v11) s) s) fun k =>
        Handle (fun (e12 : O) s =>
          if (W.isExc "ValueError" e12) = true then
            then! W.call "_debug(_, _)" [(W.s "nonnumeric port: '%s'"), port];
            k (.inr W.none) s
          else
            h e12 s) fun h =>
          then! W.call "int(_)" [port];
          k (.inl ()) s
    else
      let port := (W.glob "DEFAULT_HTTP_PORT");
      k (.inl port) s
theorem requestPort_only : Only (fun a s R => RequestPortIs W a s (Ret R) (Err R)) (requestPort W) := by same_n requestPort RequestPortIs

/-- `uppercase_escaped_char`: '%' and group 1 of the match in capital letters. -/
def UppercaseEscapedCharIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let match' := a;
  after x1 := W.call "_.group(_)" [match', (W.int 1)];
  after x2 := W.call "_.upper()" [x1];
  after x3 := W.call "'%%%s' % _" [x2];
  gives x3
theorem uppercaseEscapedChar_only : Only (fun a s R => UppercaseEscapedCharIs W a s (Ret R) (Err R)) (uppercaseEscapedChar W) := by same_n uppercaseEscapedChar UppercaseEscapedCharIs

/-- `escape_path`: `urllib.parse.quote(path, HTTP_PATH_SAFE)` with each escape by `uppercase_escaped_char`. -/
def EscapePathIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let path := a;
  after x1 := W.call "urllib.parse.quote(_, _)" [path, (W.glob "HTTP_PATH_SAFE")];
  let path := x1;
  after x2 := W.call "ESCAPED_CHAR_RE.sub(_, _)" [(W.glob "uppercase_escaped_char"), path];
  let path := x2;
  gives path
theorem escapePath_only : Only (fun a s R => EscapePathIs W a s (Ret R) (Err R)) (escapePath W) := by same_n escapePath EscapePathIs

/-- `reach`: With `b` what is after the first '.': '.' and `b`, if `h` is an HDN and `b` has a '.' or is 'local'; else `h`. -/
def ReachIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let h' := a;
  after x1 := W.call "_.find(_)" [h', (W.s ".")];
  let i := x1;
  Join (fun (r2 : Unit ⊕ O) s =>
    SumE r2 (fun v3 s =>
      gives h') (fun v4 s =>
      gives v4) s) fun k =>
    after c5 := W.test "_ >= _" [i, (W.int 0)];
    if c5 = true then
      after x6 := W.call "_ + _" [i, (W.int 1)];
      after x7 := W.call "_[_:]" [h', x6];
      let b := x7;
      after x8 := W.call "_.find(_)" [b, (W.s ".")];
      let i := x8;
      Join (fun (b9 : Bool) s =>
        if b9 = true then
          after x10 := W.call "_ + _" [(W.s "."), b];
          k (.inr x10) s
        else
          k (.inl ()) s) fun k =>
        after x11 := W.call "is_HDN(_)" [h'];
        after c12 := W.truth x11;
        if c12 = true then
          Join (fun (b13 : Bool) s =>
            k b13 s) fun k =>
            after c14 := W.test "_ >= _" [i, (W.int 0)];
            if c14 = true then
              k true s
            else
              after c15 := W.test "_ == _" [b, (W.s "local")];
              k c15 s
        else
          k false s
    else
      k (.inl ()) s
theorem reach_only : Only (fun a s R => ReachIs W a s (Ret R) (Err R)) (reach W) := by same_n reach ReachIs

/-- `is_third_party`: Whether the request-host does not domain-match the reach of `request.origin_req_host`. -/
def IsThirdPartyIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let request := a;
  after x1 := W.call "request_host(_)" [request];
  let req_host := x1;
  after x2 := W.attr "origin_req_host" request;
  after x3 := W.call "reach(_)" [x2];
  after x4 := W.call "domain_match(_, _)" [req_host, x3];
  after c5 := W.truth x4;
  if (!c5) = true then
    gives (W.bool true)
  else
    gives (W.bool false)
theorem isThirdParty_only : Only (fun a s R => IsThirdPartyIs W a s (Ret R) (Err R)) (isThirdParty W) := by same_n isThirdParty IsThirdPartyIs
end
end PyLean.CoreLibs.NetMod
