import PyLean.CoreLibs.NetMod.RqProxy

/-! Lib/urllib/request.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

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

/-- `getproxies_environment`: Of the variables whose name is longer than 5 and ends with '_proxy' in any letters: the first pass takes each that is not empty under the name before it in lower case; 'http' is taken out if there is REQUEST_METHOD; the second pass lets those that end with '_proxy' in small letters win, an empty one takes the entry out. -/
def PxEnvIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x1 := W.call "{}" [];
  let proxies := x1;
  after x2 := W.call "[]" [];
  let environment := x2;
  Join (fun (r4 : O × O × O) s =>
    let name := r4.1;
    let value := r4.2.1;
    let proxy_name := r4.2.2;
    Join (fun (r5 : Unit) s =>
      Join (fun (r7 : O × O × O) s =>
        let name := r7.1;
        let value := r7.2.1;
        let proxy_name := r7.2.2;
        gives proxies) fun k =>
        OverE W h n environment (name, value, proxy_name) (fun (st : O × O × O) i6 s k =>
          let name := st.1;
          let value := st.2.1;
          let proxy_name := st.2.2;
          after l8 := unp W 3 i6;
          let name := l8.getD 0 W.none;
          let value := l8.getD 1 W.none;
          let proxy_name := l8.getD 2 W.none;
          Join (fun (r9 : Unit) s =>
            k (.inl (name, value, proxy_name)) s) fun k =>
            after x11 := W.call "_[_:]" [name, (W.int (-6))];
            after c10 := W.test "_ == _" [x11, (W.s "_proxy")];
            if c10 = true then
              Join (fun (r12 : Unit) s =>
                k () s) fun k =>
                after c13 := W.truth value;
                if c13 = true then
                  then! W.call "_[_] = _" [proxies, proxy_name, value];
                  k () s
                else
                  then! W.call "_.pop(_, _)" [proxies, proxy_name, W.none];
                  k () s
            else
              k () s) (fun st => st) s k) fun k =>
      after c14 := W.test "_ in _" [(W.s "REQUEST_METHOD"), (W.glob "os.environ")];
      if c14 = true then
        then! W.call "_.pop(_, _)" [proxies, (W.s "http"), W.none];
        k () s
      else
        k () s) fun k =>
    OverE W h n (W.glob "os.environ") (W.none, W.none, W.none) (fun (st : O × O × O) i3 s k =>
      let name := st.1;
      let value := st.2.1;
      let proxy_name := st.2.2;
      let name := i3;
      Join (fun (r15 : O × O) s =>
        let value := r15.1;
        let proxy_name := r15.2;
        k (.inl (name, value, proxy_name)) s) fun k =>
        Join (fun (b16 : Bool) s =>
          if b16 = true then
            after x17 := W.call "_[_]" [(W.glob "os.environ"), name];
            let value := x17;
            after x18 := W.call "_[:_]" [name, (W.int (-6))];
            after x19 := W.call "_.lower()" [x18];
            let proxy_name := x19;
            then! W.call "_.append(_)" [environment, (W.tup [name, value, proxy_name])];
            Join (fun (r20 : Unit) s =>
              k (value, proxy_name) s) fun k =>
              after c21 := W.truth value;
              if c21 = true then
                then! W.call "_[_] = _" [proxies, proxy_name, value];
                k () s
              else
                k () s
          else
            k (value, proxy_name) s) fun k =>
          after x23 := W.call "len(_)" [name];
          after c22 := W.test "_ > _" [x23, (W.int 5)];
          if c22 = true then
            after x25 := W.call "_[_]" [name, (W.int (-6))];
            after c24 := W.test "_ == _" [x25, (W.s "_")];
            if c24 = true then
              after x27 := W.call "_[_:]" [name, (W.int (-5))];
              after x28 := W.call "_.lower()" [x27];
              after c26 := W.test "_ == _" [x28, (W.s "proxy")];
              k c26 s
            else
              k false s
          else
            k false s) (fun st => st) s k
theorem pxEnv_only (n : Nat) : Only (fun a s R => PxEnvIs W n a s (Ret R) (Err R)) (pxEnv W n) := by same_n pxEnv PxEnvIs

/-- `proxy_bypass_environment`: Of the given proxies, or for None those of the environment: False without 'no', True for '*'. Else True if one of its names, without white space and dots before it, in lower case, is the host with or without its port, or if one of them ends with '.' and the name; else False. -/
def PxBypassEnvIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let host := a.1;
  let proxies := a.2.getD W.none;
  Join (fun (r1 : O) s =>
    let proxies := r1;
    Join (fun (r2 : O ⊕ O) s =>
      SumE r2 (fun v3 s =>
        let no_proxy := v3;
        after c5 := W.test "_ == _" [no_proxy, (W.s "*")];
        if c5 = true then
          gives (W.bool true)
        else
          after x6 := W.call "_.lower()" [host];
          let host := x6;
          after x7 := W.call "_splitport(_)" [host];
          after l8 := unp W 2 x7;
          let hostonly := l8.getD 0 W.none;
          let port := l8.getD 1 W.none;
          after x9 := W.call "_.split(_)" [no_proxy, (W.s ",")];
          Join (fun (r11 : Unit ⊕ O) s =>
            SumE r11 (fun v12 s =>
              gives (W.bool false)) (fun v13 s =>
              gives v13) s) fun k =>
            OverE W h n x9 () (fun (st : Unit) i10 s k =>
              let name := i10;
              after x14 := W.call "_.strip()" [name];
              let name := x14;
              Join (fun (r15 : O ⊕ O) s =>
                SumE r15 (fun v16 s =>
                  let name := v16;
                  k (.inl ()) s) (fun v17 s =>
                  k (.inr (.inr v17)) s) s) fun k =>
                after c18 := W.truth name;
                if c18 = true then
                  after x19 := W.call "_.lstrip(_)" [name, (W.s ".")];
                  let name := x19;
                  after x20 := W.call "_.lower()" [name];
                  let name := x20;
                  Join (fun (b21 : Bool) s =>
                    if b21 = true then
                      k (.inr (W.bool true)) s
                    else
                      after x22 := W.call "_ + _" [(W.s "."), name];
                      let name := x22;
                      Join (fun (b23 : Bool) s =>
                        if b23 = true then
                          k (.inr (W.bool true)) s
                        else
                          k (.inl name) s) fun k =>
                        after x24 := W.call "_.endswith(_)" [hostonly, name];
                        after c25 := W.truth x24;
                        if c25 = true then
                          k true s
                        else
                          after x26 := W.call "_.endswith(_)" [host, name];
                          after c27 := W.truth x26;
                          k c27 s) fun k =>
                    after c28 := W.test "_ == _" [hostonly, name];
                    if c28 = true then
                      k true s
                    else
                      after c29 := W.test "_ == _" [host, name];
                      k c29 s
                else
                  k (.inl name) s) (fun st => (.inl st)) s k) (fun v4 s =>
        gives v4) s) fun k =>
      Handle (fun (e30 : O) s =>
        if (W.isExc "KeyError" e30) = true then
          k (.inr (W.bool false)) s
        else
          h e30 s) fun h =>
        after x31 := W.call "_[_]" [proxies, (W.s "no")];
        let no_proxy := x31;
        k (.inl no_proxy) s) fun k =>
    if (W.isNone proxies) = true then
      after x32 := W.call "getproxies_environment()" [];
      let proxies := x32;
      k proxies s
    else
      k proxies s
theorem pxBypassEnv_only (n : Nat) : Only (fun a s R => PxBypassEnvIs W n a s (Ret R) (Err R)) (pxBypassEnv W n) := by same_n pxBypassEnv PxBypassEnvIs

/-- `_proxy_bypass_winreg_override`: Of the tests between ';', stripped: '<local>' holds for a host without '.', another if `fnmatch` does; True at the first, else False. The host is without its port. -/
def PxWinregIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let host := a.1;
  let override := a.2;
  after fnmatch := W.call "from fnmatch import fnmatch" [];
  after x1 := W.call "_splitport(_)" [host];
  after l2 := unp W 2 x1;
  let host := l2.getD 0 W.none;
  let x_ := l2.getD 1 W.none;
  after x3 := W.call "_.split(_)" [override, (W.s ";")];
  let proxy_override := x3;
  Join (fun (r5 : Unit ⊕ O) s =>
    SumE r5 (fun v6 s =>
      gives (W.bool false)) (fun v7 s =>
      gives v7) s) fun k =>
    OverE W h n proxy_override () (fun (st : Unit) i4 s k =>
      let test := i4;
      after x8 := W.call "_.strip()" [test];
      let test := x8;
      Join (fun (r9 : Unit ⊕ O) s =>
        SumE r9 (fun v10 s =>
          k (.inl ()) s) (fun v11 s =>
          k (.inr (.inr v11)) s) s) fun k =>
        after c12 := W.test "_ == _" [test, (W.s "<local>")];
        if c12 = true then
          after c13 := W.test "_ in _" [(W.s "."), host];
          if (!c13) = true then
            k (.inr (W.bool true)) s
          else
            k (.inl ()) s
        else
          after x14 := W.call "_(_, _)" [fnmatch, host, test];
          after c15 := W.truth x14;
          if c15 = true then
            k (.inr (W.bool true)) s
          else
            k (.inl ()) s) (fun st => (.inl st)) s k
theorem pxWinreg_only (n : Nat) : Only (fun a s R => PxWinregIs W n a s (Ret R) (Err R)) (pxWinreg W n) := by same_n pxWinreg PxWinregIs

/-- `proxy_bypass_macosx_sysconf`: `_proxy_bypass_macosx_sysconf` of the host and the settings of the system. -/
def PxBypassMacIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let host := a;
  after x1 := W.call "_get_proxy_settings()" [];
  let proxy_settings := x1;
  after x2 := W.call "_proxy_bypass_macosx_sysconf(_, _)" [host, proxy_settings];
  gives x2
theorem pxBypassMac_only : Only (fun a s R => PxBypassMacIs W a s (Ret R) (Err R)) (pxBypassMac W) := by same_n pxBypassMac PxBypassMacIs

/-- `getproxies_macosx_sysconf`: `_get_proxies()`. -/
def PxMacIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x1 := W.call "_get_proxies()" [];
  gives x1
theorem pxMac_only : Only (fun a s R => PxMacIs W a s (Ret R) (Err R)) (pxMac W) := by same_n pxMac PxMacIs

/-- `proxy_bypass`: On macOS: with proxies in the environment `proxy_bypass_environment` of them, else that of the system. -/
def PxBypassIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let host := a;
  after x1 := W.call "getproxies_environment()" [];
  let proxies := x1;
  after c2 := W.truth proxies;
  if c2 = true then
    after x3 := W.call "proxy_bypass_environment(_, _)" [host, proxies];
    gives x3
  else
    after x4 := W.call "proxy_bypass_macosx_sysconf(_)" [host];
    gives x4
theorem pxBypass_only : Only (fun a s R => PxBypassIs W a s (Ret R) (Err R)) (pxBypass W) := by same_n pxBypass PxBypassIs

/-- `getproxies`: On macOS: the proxies of the environment, or if there are none those of the system. -/
def PxGetIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Join (fun (x1 : O) s =>
    gives x1) fun k =>
    after x2 := W.call "getproxies_environment()" [];
    after c3 := W.truth x2;
    if c3 = true then
      k x2 s
    else
      after x4 := W.call "getproxies_macosx_sysconf()" [];
      k x4 s
theorem pxGet_only : Only (fun a s R => PxGetIs W a s (Ret R) (Err R)) (pxGet W) := by same_n pxGet PxGetIs
end
end PyLean.CoreLibs.NetMod
