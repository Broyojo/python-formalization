import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/request.py, CPython 3.15.2: wrong functions -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- A `urlopen` that does not keep the opener -/
def rqUrlopen_w1 (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let data := a.2.1.getD W.none
  let timeout := a.2.2.1.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let context := a.2.2.2.getD W.none
  let r1 ← joined (α := O) (do
    let c3 ← W.truth context
    if c3 = true then do
      let x4 ← W.call "HTTPSHandler(context=_)" [context]
      let https_handler := x4
      let x5 ← W.call "build_opener(_)" [https_handler]
      let opener := x5
      return opener
    else do
      let r6 ← joined (α := O) (do
        let x7 ← W.call "_opener" []
        if (W.isNone x7) = true then do
          let x8 ← W.call "build_opener()" []
          let opener := x8
          return opener
        else do
          let x9 ← W.call "_opener" []
          let opener := x9
          return opener)
      let opener := r6
      return opener)
  let opener := r1
  let x2 ← W.call "_.open(_, _, _)" [opener, url, data, timeout]
  return x2

/-- A `urlopen` that forgets the timeout -/
def rqUrlopen_w2 (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let data := a.2.1.getD W.none
  let timeout := a.2.2.1.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let context := a.2.2.2.getD W.none
  let r1 ← joined (α := O) (do
    let c3 ← W.truth context
    if c3 = true then do
      let x4 ← W.call "HTTPSHandler(context=_)" [context]
      let https_handler := x4
      let x5 ← W.call "build_opener(_)" [https_handler]
      let opener := x5
      return opener
    else do
      let r6 ← joined (α := O) (do
        let x7 ← W.call "_opener" []
        if (W.isNone x7) = true then do
          let x8 ← W.call "build_opener()" []
          do_ W "_opener = _" [x8]
          let opener := x8
          return opener
        else do
          let x9 ← W.call "_opener" []
          let opener := x9
          return opener)
      let opener := r6
      return opener)
  let opener := r1
  let x2 ← W.call "_.open(_, _)" [opener, url, data]
  return x2

/-- A `urlopen` that has the condition `context` the other way round -/
def rqUrlopen_w3 (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let data := a.2.1.getD W.none
  let timeout := a.2.2.1.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let context := a.2.2.2.getD W.none
  let r1 ← joined (α := O) (do
    let c3 ← W.truth context
    if (!c3) = true then do
      let x4 ← W.call "HTTPSHandler(context=_)" [context]
      let https_handler := x4
      let x5 ← W.call "build_opener(_)" [https_handler]
      let opener := x5
      return opener
    else do
      let r6 ← joined (α := O) (do
        let x7 ← W.call "_opener" []
        if (W.isNone x7) = true then do
          let x8 ← W.call "build_opener()" []
          do_ W "_opener = _" [x8]
          let opener := x8
          return opener
        else do
          let x9 ← W.call "_opener" []
          let opener := x9
          return opener)
      let opener := r6
      return opener)
  let opener := r1
  let x2 ← W.call "_.open(_, _, _)" [opener, url, data, timeout]
  return x2

/-- A `install_opener` that forgets the opener -/
def rqInstall_w1 (a : O) : M U O O := do
  let opener := a
  do_ W "_opener = _" [W.none]
  return W.none

/-- A `install_opener` that calls it -/
def rqInstall_w2 (a : O) : M U O O := do
  let opener := a
  let x1 ← W.call "_()" [opener]
  do_ W "_opener = _" [x1]
  return W.none

/-- A `install_opener` that does nothing -/
def rqInstall_w3 (a : O) : M U O O := do
  let opener := a
  return W.none

/-- A `urlretrieve` that complains of too many bytes -/
def rqRetrieve_w1 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let filename := a.2.1.getD W.none
  let reporthook := a.2.2.1.getD W.none
  let data := a.2.2.2.getD W.none
  let x1 ← W.call "_splittype(_)" [url]
  let l2 ← unp W 2 x1
  let url_type := l2.getD 0 W.none
  let path := l2.getD 1 W.none
  let x3 ← W.call "urlopen(_, _)" [url, data]
  let x4 ← W.call "contextlib.closing(_)" [x3]
  let r5 ← joined (α := (O × O × O) ⊕ O) (do
    withE W x4 fun fp => do
      let x12 ← W.call "_.info()" [fp]
      let headers := x12
      let b13 ← joined (do
        let c37 ← W.test "_ == _" [url_type, (W.s "file")]
        if c37 = true then do
          let c38 ← W.truth filename
          return (!c38)
        else do
          return false)
      if b13 = true then do
        let x14 ← W.call "os.path.normpath(_)" [path]
        return (.inr (W.tup [x14, headers]))
      else do
        let r15 ← joined (α := O × O) (do
          let c33 ← W.truth filename
          if c33 = true then do
            let x34 ← W.call "open(_, _)" [filename, (W.s "wb")]
            let tfp := x34
            return (tfp, filename)
          else do
            let x35 ← W.call "tempfile.NamedTemporaryFile(delete=_)" [(W.bool false)]
            let tfp := x35
            let x36 ← W.attr "name" tfp
            let filename := x36
            do_ W "_url_tempfiles.append(_)" [filename]
            return (tfp, filename))
        let tfp := r15.1
        let filename := r15.2
        let r17 ← joined (α := O × O × O) (do
          withE W tfp fun f16 => do
            let result := (W.tup [filename, headers])
            let x18 ← W.call "_ * _" [(W.int 1024), (W.int 8)]
            let bs := x18
            let size := (W.int (-1))
            let read := (W.int 0)
            let blocknum := (W.int 0)
            let r19 ← joined (α := O) (do
              let c30 ← W.test "_ in _" [(W.s "content-length"), headers]
              if c30 = true then do
                let x31 ← W.call "_[_]" [headers, (W.s "Content-Length")]
                let x32 ← W.call "int(_)" [x31]
                let size := x32
                return size
              else do
                return size)
            let size := r19
            let r20 ← joined (α := Unit) (do
              let c29 ← W.truth reporthook
              if c29 = true then do
                do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                return ()
              else do
                return ())
            let r21 ← joined (α := O × O) (do
              whileX W (fun (st : O × O) => do
                let read := st.1
                let blocknum := st.2
                let x22 ← W.call "_.read(_)" [fp, bs]
                let block := x22
                let c23 ← W.truth block
                if (!c23) = true then do
                  return (.inr (read, blocknum))
                else do
                  let x24 ← W.call "len(_)" [block]
                  let x25 ← W.call "_ += _" [read, x24]
                  let read := x25
                  do_ W "_.write(_)" [tfp, block]
                  let x26 ← W.call "_ += _" [blocknum, (W.int 1)]
                  let blocknum := x26
                  let r27 ← joined (α := Unit) (do
                    let c28 ← W.truth reporthook
                    if c28 = true then do
                      do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                      return ()
                    else do
                      return ())
                  return (.inl (read, blocknum))) n (read, blocknum))
            let read := r21.1
            let blocknum := r21.2
            return (result, size, read))
        let result := r17.1
        let size := r17.2.1
        let read := r17.2.2
        return (.inl (result, size, read)))
  sumE r5 (fun v6 => do
    let result := v6.1
    let size := v6.2.1
    let read := v6.2.2
    let b8 ← joined (do
      let c10 ← W.test "_ >= _" [size, (W.int 0)]
      if c10 = true then do
        let c11 ← W.test "_ > _" [read, size]
        return c11
      else do
        return false)
    if b8 = true then do
      let x9 ← W.call "'retrieval incomplete: got only %i out of %i bytes' % (_, _)" [read, size]
      raise (W.exc "ContentTooShortError" [x9, result])
    else do
      return result) fun v7 => do
    return v7

/-- A `urlretrieve` that reads smaller blocks -/
def rqRetrieve_w2 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let filename := a.2.1.getD W.none
  let reporthook := a.2.2.1.getD W.none
  let data := a.2.2.2.getD W.none
  let x1 ← W.call "_splittype(_)" [url]
  let l2 ← unp W 2 x1
  let url_type := l2.getD 0 W.none
  let path := l2.getD 1 W.none
  let x3 ← W.call "urlopen(_, _)" [url, data]
  let x4 ← W.call "contextlib.closing(_)" [x3]
  let r5 ← joined (α := (O × O × O) ⊕ O) (do
    withE W x4 fun fp => do
      let x12 ← W.call "_.info()" [fp]
      let headers := x12
      let b13 ← joined (do
        let c37 ← W.test "_ == _" [url_type, (W.s "file")]
        if c37 = true then do
          let c38 ← W.truth filename
          return (!c38)
        else do
          return false)
      if b13 = true then do
        let x14 ← W.call "os.path.normpath(_)" [path]
        return (.inr (W.tup [x14, headers]))
      else do
        let r15 ← joined (α := O × O) (do
          let c33 ← W.truth filename
          if c33 = true then do
            let x34 ← W.call "open(_, _)" [filename, (W.s "wb")]
            let tfp := x34
            return (tfp, filename)
          else do
            let x35 ← W.call "tempfile.NamedTemporaryFile(delete=_)" [(W.bool false)]
            let tfp := x35
            let x36 ← W.attr "name" tfp
            let filename := x36
            do_ W "_url_tempfiles.append(_)" [filename]
            return (tfp, filename))
        let tfp := r15.1
        let filename := r15.2
        let r17 ← joined (α := O × O × O) (do
          withE W tfp fun f16 => do
            let result := (W.tup [filename, headers])
            let x18 ← W.call "_ * _" [(W.int 1024), (W.int 4)]
            let bs := x18
            let size := (W.int (-1))
            let read := (W.int 0)
            let blocknum := (W.int 0)
            let r19 ← joined (α := O) (do
              let c30 ← W.test "_ in _" [(W.s "content-length"), headers]
              if c30 = true then do
                let x31 ← W.call "_[_]" [headers, (W.s "Content-Length")]
                let x32 ← W.call "int(_)" [x31]
                let size := x32
                return size
              else do
                return size)
            let size := r19
            let r20 ← joined (α := Unit) (do
              let c29 ← W.truth reporthook
              if c29 = true then do
                do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                return ()
              else do
                return ())
            let r21 ← joined (α := O × O) (do
              whileX W (fun (st : O × O) => do
                let read := st.1
                let blocknum := st.2
                let x22 ← W.call "_.read(_)" [fp, bs]
                let block := x22
                let c23 ← W.truth block
                if (!c23) = true then do
                  return (.inr (read, blocknum))
                else do
                  let x24 ← W.call "len(_)" [block]
                  let x25 ← W.call "_ += _" [read, x24]
                  let read := x25
                  do_ W "_.write(_)" [tfp, block]
                  let x26 ← W.call "_ += _" [blocknum, (W.int 1)]
                  let blocknum := x26
                  let r27 ← joined (α := Unit) (do
                    let c28 ← W.truth reporthook
                    if c28 = true then do
                      do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                      return ()
                    else do
                      return ())
                  return (.inl (read, blocknum))) n (read, blocknum))
            let read := r21.1
            let blocknum := r21.2
            return (result, size, read))
        let result := r17.1
        let size := r17.2.1
        let read := r17.2.2
        return (.inl (result, size, read)))
  sumE r5 (fun v6 => do
    let result := v6.1
    let size := v6.2.1
    let read := v6.2.2
    let b8 ← joined (do
      let c10 ← W.test "_ >= _" [size, (W.int 0)]
      if c10 = true then do
        let c11 ← W.test "_ < _" [read, size]
        return c11
      else do
        return false)
    if b8 = true then do
      let x9 ← W.call "'retrieval incomplete: got only %i out of %i bytes' % (_, _)" [read, size]
      raise (W.exc "ContentTooShortError" [x9, result])
    else do
      return result) fun v7 => do
    return v7

/-- A `urlretrieve` that forgets the temporary file -/
def rqRetrieve_w3 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let filename := a.2.1.getD W.none
  let reporthook := a.2.2.1.getD W.none
  let data := a.2.2.2.getD W.none
  let x1 ← W.call "_splittype(_)" [url]
  let l2 ← unp W 2 x1
  let url_type := l2.getD 0 W.none
  let path := l2.getD 1 W.none
  let x3 ← W.call "urlopen(_, _)" [url, data]
  let x4 ← W.call "contextlib.closing(_)" [x3]
  let r5 ← joined (α := (O × O × O) ⊕ O) (do
    withE W x4 fun fp => do
      let x12 ← W.call "_.info()" [fp]
      let headers := x12
      let b13 ← joined (do
        let c37 ← W.test "_ == _" [url_type, (W.s "file")]
        if c37 = true then do
          let c38 ← W.truth filename
          return (!c38)
        else do
          return false)
      if b13 = true then do
        let x14 ← W.call "os.path.normpath(_)" [path]
        return (.inr (W.tup [x14, headers]))
      else do
        let r15 ← joined (α := O × O) (do
          let c33 ← W.truth filename
          if c33 = true then do
            let x34 ← W.call "open(_, _)" [filename, (W.s "wb")]
            let tfp := x34
            return (tfp, filename)
          else do
            let x35 ← W.call "tempfile.NamedTemporaryFile(delete=_)" [(W.bool false)]
            let tfp := x35
            let x36 ← W.attr "name" tfp
            let filename := x36
            return (tfp, filename))
        let tfp := r15.1
        let filename := r15.2
        let r17 ← joined (α := O × O × O) (do
          withE W tfp fun f16 => do
            let result := (W.tup [filename, headers])
            let x18 ← W.call "_ * _" [(W.int 1024), (W.int 8)]
            let bs := x18
            let size := (W.int (-1))
            let read := (W.int 0)
            let blocknum := (W.int 0)
            let r19 ← joined (α := O) (do
              let c30 ← W.test "_ in _" [(W.s "content-length"), headers]
              if c30 = true then do
                let x31 ← W.call "_[_]" [headers, (W.s "Content-Length")]
                let x32 ← W.call "int(_)" [x31]
                let size := x32
                return size
              else do
                return size)
            let size := r19
            let r20 ← joined (α := Unit) (do
              let c29 ← W.truth reporthook
              if c29 = true then do
                do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                return ()
              else do
                return ())
            let r21 ← joined (α := O × O) (do
              whileX W (fun (st : O × O) => do
                let read := st.1
                let blocknum := st.2
                let x22 ← W.call "_.read(_)" [fp, bs]
                let block := x22
                let c23 ← W.truth block
                if (!c23) = true then do
                  return (.inr (read, blocknum))
                else do
                  let x24 ← W.call "len(_)" [block]
                  let x25 ← W.call "_ += _" [read, x24]
                  let read := x25
                  do_ W "_.write(_)" [tfp, block]
                  let x26 ← W.call "_ += _" [blocknum, (W.int 1)]
                  let blocknum := x26
                  let r27 ← joined (α := Unit) (do
                    let c28 ← W.truth reporthook
                    if c28 = true then do
                      do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                      return ()
                    else do
                      return ())
                  return (.inl (read, blocknum))) n (read, blocknum))
            let read := r21.1
            let blocknum := r21.2
            return (result, size, read))
        let result := r17.1
        let size := r17.2.1
        let read := r17.2.2
        return (.inl (result, size, read)))
  sumE r5 (fun v6 => do
    let result := v6.1
    let size := v6.2.1
    let read := v6.2.2
    let b8 ← joined (do
      let c10 ← W.test "_ >= _" [size, (W.int 0)]
      if c10 = true then do
        let c11 ← W.test "_ < _" [read, size]
        return c11
      else do
        return false)
    if b8 = true then do
      let x9 ← W.call "'retrieval incomplete: got only %i out of %i bytes' % (_, _)" [read, size]
      raise (W.exc "ContentTooShortError" [x9, result])
    else do
      return result) fun v7 => do
    return v7

/-- A `urlretrieve` that has the condition `size >= 0 and read < size` the other way round -/
def rqRetrieve_w4 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let filename := a.2.1.getD W.none
  let reporthook := a.2.2.1.getD W.none
  let data := a.2.2.2.getD W.none
  let x1 ← W.call "_splittype(_)" [url]
  let l2 ← unp W 2 x1
  let url_type := l2.getD 0 W.none
  let path := l2.getD 1 W.none
  let x3 ← W.call "urlopen(_, _)" [url, data]
  let x4 ← W.call "contextlib.closing(_)" [x3]
  let r5 ← joined (α := (O × O × O) ⊕ O) (do
    withE W x4 fun fp => do
      let x12 ← W.call "_.info()" [fp]
      let headers := x12
      let b13 ← joined (do
        let c37 ← W.test "_ == _" [url_type, (W.s "file")]
        if c37 = true then do
          let c38 ← W.truth filename
          return (!c38)
        else do
          return false)
      if b13 = true then do
        let x14 ← W.call "os.path.normpath(_)" [path]
        return (.inr (W.tup [x14, headers]))
      else do
        let r15 ← joined (α := O × O) (do
          let c33 ← W.truth filename
          if c33 = true then do
            let x34 ← W.call "open(_, _)" [filename, (W.s "wb")]
            let tfp := x34
            return (tfp, filename)
          else do
            let x35 ← W.call "tempfile.NamedTemporaryFile(delete=_)" [(W.bool false)]
            let tfp := x35
            let x36 ← W.attr "name" tfp
            let filename := x36
            do_ W "_url_tempfiles.append(_)" [filename]
            return (tfp, filename))
        let tfp := r15.1
        let filename := r15.2
        let r17 ← joined (α := O × O × O) (do
          withE W tfp fun f16 => do
            let result := (W.tup [filename, headers])
            let x18 ← W.call "_ * _" [(W.int 1024), (W.int 8)]
            let bs := x18
            let size := (W.int (-1))
            let read := (W.int 0)
            let blocknum := (W.int 0)
            let r19 ← joined (α := O) (do
              let c30 ← W.test "_ in _" [(W.s "content-length"), headers]
              if c30 = true then do
                let x31 ← W.call "_[_]" [headers, (W.s "Content-Length")]
                let x32 ← W.call "int(_)" [x31]
                let size := x32
                return size
              else do
                return size)
            let size := r19
            let r20 ← joined (α := Unit) (do
              let c29 ← W.truth reporthook
              if c29 = true then do
                do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                return ()
              else do
                return ())
            let r21 ← joined (α := O × O) (do
              whileX W (fun (st : O × O) => do
                let read := st.1
                let blocknum := st.2
                let x22 ← W.call "_.read(_)" [fp, bs]
                let block := x22
                let c23 ← W.truth block
                if (!c23) = true then do
                  return (.inr (read, blocknum))
                else do
                  let x24 ← W.call "len(_)" [block]
                  let x25 ← W.call "_ += _" [read, x24]
                  let read := x25
                  do_ W "_.write(_)" [tfp, block]
                  let x26 ← W.call "_ += _" [blocknum, (W.int 1)]
                  let blocknum := x26
                  let r27 ← joined (α := Unit) (do
                    let c28 ← W.truth reporthook
                    if c28 = true then do
                      do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                      return ()
                    else do
                      return ())
                  return (.inl (read, blocknum))) n (read, blocknum))
            let read := r21.1
            let blocknum := r21.2
            return (result, size, read))
        let result := r17.1
        let size := r17.2.1
        let read := r17.2.2
        return (.inl (result, size, read)))
  sumE r5 (fun v6 => do
    let result := v6.1
    let size := v6.2.1
    let read := v6.2.2
    let b8 ← joined (do
      let c10 ← W.test "_ >= _" [size, (W.int 0)]
      if c10 = true then do
        let c11 ← W.test "_ < _" [read, size]
        return c11
      else do
        return false)
    if (!b8) = true then do
      let x9 ← W.call "'retrieval incomplete: got only %i out of %i bytes' % (_, _)" [read, size]
      raise (W.exc "ContentTooShortError" [x9, result])
    else do
      return result) fun v7 => do
    return v7

/-- A `urlcleanup` that removes directories -/
def rqCleanup_w1 (n : Nat) (a : Unit) : M U O O := do
  let r2 ← joined (α := Unit) (do
    overE W n (W.glob "_url_tempfiles") () (fun (st : Unit) i1 => do
      let temp_file := i1
      let r5 ← joined (α := Unit) (do
        catchX (do
          do_ W "os.rmdir(_)" [temp_file]
          return ()) fun e6 => do
          if (W.isExc "OSError" e6) = true then do
            return ()
          else do
            raise e6)
      return (.inl ())) fun st => st)
  do_ W "del _[:]" [(W.glob "_url_tempfiles")]
  let x3 ← W.call "_opener" []
  let c4 ← W.truth x3
  if c4 = true then do
    do_ W "_opener = _" [W.none]
    return W.none
  else do
    return W.none

/-- A `urlcleanup` that does not empty the list -/
def rqCleanup_w2 (n : Nat) (a : Unit) : M U O O := do
  let r2 ← joined (α := Unit) (do
    overE W n (W.glob "_url_tempfiles") () (fun (st : Unit) i1 => do
      let temp_file := i1
      let r5 ← joined (α := Unit) (do
        catchX (do
          do_ W "os.unlink(_)" [temp_file]
          return ()) fun e6 => do
          if (W.isExc "OSError" e6) = true then do
            return ()
          else do
            raise e6)
      return (.inl ())) fun st => st)
  let x3 ← W.call "_opener" []
  let c4 ← W.truth x3
  if c4 = true then do
    do_ W "_opener = _" [W.none]
    return W.none
  else do
    return W.none

/-- A `urlcleanup` that lets an OSError out -/
def rqCleanup_w3 (n : Nat) (a : Unit) : M U O O := do
  let r2 ← joined (α := Unit) (do
    overE W n (W.glob "_url_tempfiles") () (fun (st : Unit) i1 => do
      let temp_file := i1
      let r5 ← joined (α := Unit) (do
        catchX (do
          do_ W "os.unlink(_)" [temp_file]
          return ()) fun e6 => do
          if (W.isExc "ValueError" e6) = true then do
            return ()
          else do
            raise e6)
      return (.inl ())) fun st => st)
  do_ W "del _[:]" [(W.glob "_url_tempfiles")]
  let x3 ← W.call "_opener" []
  let c4 ← W.truth x3
  if c4 = true then do
    do_ W "_opener = _" [W.none]
    return W.none
  else do
    return W.none

/-- A `urlcleanup` that has the condition `_opener` the other way round -/
def rqCleanup_w4 (n : Nat) (a : Unit) : M U O O := do
  let r2 ← joined (α := Unit) (do
    overE W n (W.glob "_url_tempfiles") () (fun (st : Unit) i1 => do
      let temp_file := i1
      let r5 ← joined (α := Unit) (do
        catchX (do
          do_ W "os.unlink(_)" [temp_file]
          return ()) fun e6 => do
          if (W.isExc "OSError" e6) = true then do
            return ()
          else do
            raise e6)
      return (.inl ())) fun st => st)
  do_ W "del _[:]" [(W.glob "_url_tempfiles")]
  let x3 ← W.call "_opener" []
  let c4 ← W.truth x3
  if (!c4) = true then do
    do_ W "_opener = _" [W.none]
    return W.none
  else do
    return W.none

/-- A `request_host` that has no default -/
def rqHost_w1 (a : O) : M U O O := do
  let request := a
  let x1 ← W.attr "full_url" request
  let url := x1
  let x2 ← W.call "urlparse(_)" [url]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let r4 ← joined (α := O) (do
    let c7 ← W.test "_ == _" [host, (W.s "")]
    if c7 = true then do
      let x8 ← W.call "_.get_header(_)" [request, (W.s "Host")]
      let host := x8
      return host
    else do
      return host)
  let host := r4
  let x5 ← W.call "_cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)]
  let host := x5
  let x6 ← W.call "_.lower()" [host]
  return x6

/-- A `request_host` that keeps capital letters -/
def rqHost_w2 (a : O) : M U O O := do
  let request := a
  let x1 ← W.attr "full_url" request
  let url := x1
  let x2 ← W.call "urlparse(_)" [url]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let r4 ← joined (α := O) (do
    let c6 ← W.test "_ == _" [host, (W.s "")]
    if c6 = true then do
      let x7 ← W.call "_.get_header(_, _)" [request, (W.s "Host"), (W.s "")]
      let host := x7
      return host
    else do
      return host)
  let host := r4
  let x5 ← W.call "_cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)]
  let host := x5
  return host

/-- A `request_host` that has the condition `host == ''` the other way round -/
def rqHost_w3 (a : O) : M U O O := do
  let request := a
  let x1 ← W.attr "full_url" request
  let url := x1
  let x2 ← W.call "urlparse(_)" [url]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let r4 ← joined (α := O) (do
    let c7 ← W.test "_ == _" [host, (W.s "")]
    if (!c7) = true then do
      let x8 ← W.call "_.get_header(_, _)" [request, (W.s "Host"), (W.s "")]
      let host := x8
      return host
    else do
      return host)
  let host := r4
  let x5 ← W.call "_cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)]
  let host := x5
  let x6 ← W.call "_.lower()" [host]
  return x6

/-- A `Request.__init__` that sets a method None -/
def rqInit_w1 (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let data := a.2.2.1.getD W.none
  let headers := a.2.2.2.1.getD (W.glob "{}")
  let origin_req_host := a.2.2.2.2.1.getD W.none
  let unverifiable := a.2.2.2.2.2.1.getD (W.bool false)
  let method := a.2.2.2.2.2.2.getD W.none
  W.setattr "full_url" self url
  let x1 ← W.call "{}" []
  W.setattr "headers" self x1
  let x2 ← W.call "{}" []
  W.setattr "unredirected_hdrs" self x2
  W.setattr "_data" self W.none
  W.setattr "data" self data
  W.setattr "_tunnel_host" self W.none
  let x3 ← W.call "_.items()" [headers]
  let r5 ← joined (α := Unit) (do
    overE W n x3 () (fun (st : Unit) i4 => do
      let l8 ← unp W 2 i4
      let key := l8.getD 0 W.none
      let value := l8.getD 1 W.none
      do_ W "_.add_header(_, _)" [self, key, value]
      return (.inl ())) fun st => st)
  let r6 ← joined (α := O) (do
    if (W.isNone origin_req_host) = true then do
      let x7 ← W.call "request_host(_)" [self]
      let origin_req_host := x7
      return origin_req_host
    else do
      return origin_req_host)
  let origin_req_host := r6
  W.setattr "origin_req_host" self origin_req_host
  W.setattr "unverifiable" self unverifiable
  W.setattr "method" self method
  return W.none

/-- A `Request.__init__` that replaces an empty host -/
def rqInit_w2 (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let data := a.2.2.1.getD W.none
  let headers := a.2.2.2.1.getD (W.glob "{}")
  let origin_req_host := a.2.2.2.2.1.getD W.none
  let unverifiable := a.2.2.2.2.2.1.getD (W.bool false)
  let method := a.2.2.2.2.2.2.getD W.none
  W.setattr "full_url" self url
  let x1 ← W.call "{}" []
  W.setattr "headers" self x1
  let x2 ← W.call "{}" []
  W.setattr "unredirected_hdrs" self x2
  W.setattr "_data" self W.none
  W.setattr "data" self data
  W.setattr "_tunnel_host" self W.none
  let x3 ← W.call "_.items()" [headers]
  let r5 ← joined (α := Unit) (do
    overE W n x3 () (fun (st : Unit) i4 => do
      let l10 ← unp W 2 i4
      let key := l10.getD 0 W.none
      let value := l10.getD 1 W.none
      do_ W "_.add_header(_, _)" [self, key, value]
      return (.inl ())) fun st => st)
  let r6 ← joined (α := O) (do
    let c8 ← W.truth origin_req_host
    if (!c8) = true then do
      let x9 ← W.call "request_host(_)" [self]
      let origin_req_host := x9
      return origin_req_host
    else do
      return origin_req_host)
  let origin_req_host := r6
  W.setattr "origin_req_host" self origin_req_host
  W.setattr "unverifiable" self unverifiable
  let c7 ← W.truth method
  if c7 = true then do
    W.setattr "method" self method
    return W.none
  else do
    return W.none

/-- A `Request.__init__` that forgets the flag -/
def rqInit_w3 (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let data := a.2.2.1.getD W.none
  let headers := a.2.2.2.1.getD (W.glob "{}")
  let origin_req_host := a.2.2.2.2.1.getD W.none
  let unverifiable := a.2.2.2.2.2.1.getD (W.bool false)
  let method := a.2.2.2.2.2.2.getD W.none
  W.setattr "full_url" self url
  let x1 ← W.call "{}" []
  W.setattr "headers" self x1
  let x2 ← W.call "{}" []
  W.setattr "unredirected_hdrs" self x2
  W.setattr "_data" self W.none
  W.setattr "data" self data
  W.setattr "_tunnel_host" self W.none
  let x3 ← W.call "_.items()" [headers]
  let r5 ← joined (α := Unit) (do
    overE W n x3 () (fun (st : Unit) i4 => do
      let l9 ← unp W 2 i4
      let key := l9.getD 0 W.none
      let value := l9.getD 1 W.none
      do_ W "_.add_header(_, _)" [self, key, value]
      return (.inl ())) fun st => st)
  let r6 ← joined (α := O) (do
    if (W.isNone origin_req_host) = true then do
      let x8 ← W.call "request_host(_)" [self]
      let origin_req_host := x8
      return origin_req_host
    else do
      return origin_req_host)
  let origin_req_host := r6
  W.setattr "origin_req_host" self origin_req_host
  W.setattr "unverifiable" self (W.bool false)
  let c7 ← W.truth method
  if c7 = true then do
    W.setattr "method" self method
    return W.none
  else do
    return W.none

/-- A `Request.__init__` that does not do `self.full_url = url` -/
def rqInit_w4 (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let data := a.2.2.1.getD W.none
  let headers := a.2.2.2.1.getD (W.glob "{}")
  let origin_req_host := a.2.2.2.2.1.getD W.none
  let unverifiable := a.2.2.2.2.2.1.getD (W.bool false)
  let method := a.2.2.2.2.2.2.getD W.none
  let x1 ← W.call "{}" []
  W.setattr "headers" self x1
  let x2 ← W.call "{}" []
  W.setattr "unredirected_hdrs" self x2
  W.setattr "_data" self W.none
  W.setattr "data" self data
  W.setattr "_tunnel_host" self W.none
  let x3 ← W.call "_.items()" [headers]
  let r5 ← joined (α := Unit) (do
    overE W n x3 () (fun (st : Unit) i4 => do
      let l9 ← unp W 2 i4
      let key := l9.getD 0 W.none
      let value := l9.getD 1 W.none
      do_ W "_.add_header(_, _)" [self, key, value]
      return (.inl ())) fun st => st)
  let r6 ← joined (α := O) (do
    if (W.isNone origin_req_host) = true then do
      let x8 ← W.call "request_host(_)" [self]
      let origin_req_host := x8
      return origin_req_host
    else do
      return origin_req_host)
  let origin_req_host := r6
  W.setattr "origin_req_host" self origin_req_host
  W.setattr "unverifiable" self unverifiable
  let c7 ← W.truth method
  if c7 = true then do
    W.setattr "method" self method
    return W.none
  else do
    return W.none

/-- A `Request.full_url` that forgets the '#' -/
def rqFullUrl_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fragment" self
  let c2 ← W.truth x1
  if c2 = true then do
    let x3 ← W.attr "_full_url" self
    let x4 ← W.attr "fragment" self
    let x5 ← W.call "'{}{}'.format(_, _)" [x3, x4]
    return x5
  else do
    let x6 ← W.attr "_full_url" self
    return x6

/-- A `Request.full_url` that takes the condition the other way round -/
def rqFullUrl_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fragment" self
  let c2 ← W.truth x1
  if (!c2) = true then do
    let x3 ← W.attr "_full_url" self
    let x4 ← W.attr "fragment" self
    let x5 ← W.call "'{}#{}'.format(_, _)" [x3, x4]
    return x5
  else do
    let x6 ← W.attr "_full_url" self
    return x6

/-- A `Request.full_url` that does not do `return '{}#{}'.format(self._full_url, self.fragment)` -/
def rqFullUrl_w3 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    let x3 ← W.attr "fragment" self
    let c4 ← W.truth x3
    if c4 = true then do
      return ()
    else do
      return ())
  let x2 ← W.attr "_full_url" self
  return x2

/-- A `Request.full_url=` that sets them the other way round -/
def rqSetFullUrl_w1 (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  let x1 ← W.call "unwrap(_)" [url]
  W.setattr "_full_url" self x1
  let x2 ← W.attr "_full_url" self
  let x3 ← W.call "_splittag(_)" [x2]
  let l4 ← unp W 2 x3
  W.setattr "fragment" self (l4.getD 0 W.none)
  W.setattr "_full_url" self (l4.getD 1 W.none)
  do_ W "_._parse()" [self]
  return W.none

/-- A `Request.full_url=` that does not parse -/
def rqSetFullUrl_w2 (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  let x1 ← W.call "unwrap(_)" [url]
  W.setattr "_full_url" self x1
  let x2 ← W.attr "_full_url" self
  let x3 ← W.call "_splittag(_)" [x2]
  let l4 ← unp W 2 x3
  W.setattr "_full_url" self (l4.getD 0 W.none)
  W.setattr "fragment" self (l4.getD 1 W.none)
  return W.none

/-- A `Request.full_url=` that does not do `self._full_url = unwrap(url)` -/
def rqSetFullUrl_w3 (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  let x1 ← W.attr "_full_url" self
  let x2 ← W.call "_splittag(_)" [x1]
  let l3 ← unp W 2 x2
  W.setattr "_full_url" self (l3.getD 0 W.none)
  W.setattr "fragment" self (l3.getD 1 W.none)
  do_ W "_._parse()" [self]
  return W.none

/-- A `Request.full_url$` that sets the selector None -/
def rqDelFullUrl_w1 (a : O) : M U O O := do
  let self := a
  W.setattr "_full_url" self W.none
  W.setattr "fragment" self W.none
  W.setattr "selector" self W.none
  return W.none

/-- A `Request.full_url$` that keeps the fragment -/
def rqDelFullUrl_w2 (a : O) : M U O O := do
  let self := a
  W.setattr "_full_url" self W.none
  W.setattr "selector" self (W.s "")
  return W.none

/-- A `Request.full_url$` that does not do `self._full_url = None` -/
def rqDelFullUrl_w3 (a : O) : M U O O := do
  let self := a
  W.setattr "fragment" self W.none
  W.setattr "selector" self (W.s "")
  return W.none

/-- A `Request.data` that asks itself again -/
def rqData_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "data" self
  return x1

/-- A `Request.data` that gives None for empty data -/
def rqData_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← joined (do
    let x2 ← W.attr "_data" self
    let c3 ← W.truth x2
    if c3 = true then do
      return x2
    else do
      return W.none)
  return x1

/-- A `Request.data` that has `return True` in place of `return self._data` -/
def rqData_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `Request.data=` that removes the header for equal data -/
def rqSetData_w1 (a : O × O) : M U O O := do
  let self := a.1
  let data := a.2
  let x1 ← W.attr "_data" self
  if (!W.same data x1) = true then do
    W.setattr "_data" self data
    let r2 ← joined (α := Unit) (do
      let x3 ← W.call "_.has_header(_)" [self, (W.s "Content-length")]
      let c4 ← W.truth x3
      if c4 = true then do
        do_ W "_.remove_header(_)" [self, (W.s "Content-length")]
        return ()
      else do
        return ())
    return W.none
  else do
    return W.none

/-- A `Request.data=` that does not set the data -/
def rqSetData_w2 (a : O × O) : M U O O := do
  let self := a.1
  let data := a.2
  let x2 ← W.attr "_data" self
  let c1 ← W.test "_ != _" [data, x2]
  if c1 = true then do
    let r3 ← joined (α := Unit) (do
      let x4 ← W.call "_.has_header(_)" [self, (W.s "Content-length")]
      let c5 ← W.truth x4
      if c5 = true then do
        do_ W "_.remove_header(_)" [self, (W.s "Content-length")]
        return ()
      else do
        return ())
    return W.none
  else do
    return W.none

/-- A `Request.data=` that has the condition `data != self._data` the other way round -/
def rqSetData_w3 (a : O × O) : M U O O := do
  let self := a.1
  let data := a.2
  let x2 ← W.attr "_data" self
  let c1 ← W.test "_ != _" [data, x2]
  if (!c1) = true then do
    W.setattr "_data" self data
    let r3 ← joined (α := Unit) (do
      let x4 ← W.call "_.has_header(_)" [self, (W.s "Content-length")]
      let c5 ← W.truth x4
      if c5 = true then do
        do_ W "_.remove_header(_)" [self, (W.s "Content-length")]
        return ()
      else do
        return ())
    return W.none
  else do
    return W.none

/-- A `Request.data$` that goes past the setter -/
def rqDelData_w1 (a : O) : M U O O := do
  let self := a
  W.setattr "_data" self W.none
  return W.none

/-- A `Request.data$` that sets empty data -/
def rqDelData_w2 (a : O) : M U O O := do
  let self := a
  W.setattr "data" self (W.glob "b''")
  return W.none

/-- A `Request.data$` that does not do `self.data = None` -/
def rqDelData_w3 (a : O) : M U O O := do
  let self := a
  return W.none

/-- A `Request._parse` that does not unquote the host -/
def rqParse_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_full_url" self
  let x2 ← W.call "_splittype(_)" [x1]
  let l3 ← unp W 2 x2
  W.setattr "type" self (l3.getD 0 W.none)
  let rest := l3.getD 1 W.none
  let x4 ← W.attr "type" self
  if (W.isNone x4) = true then do
    let x5 ← W.attr "full_url" self
    let x6 ← W.call "'unknown url type: %r' % _" [x5]
    raise (W.exc "ValueError" [x6])
  else do
    let x7 ← W.call "_splithost(_)" [rest]
    let l8 ← unp W 2 x7
    W.setattr "host" self (l8.getD 0 W.none)
    W.setattr "selector" self (l8.getD 1 W.none)
    let x9 ← W.attr "host" self
    let c10 ← W.truth x9
    if c10 = true then do
      return W.none
    else do
      return W.none

/-- A `Request._parse` that is content without a type -/
def rqParse_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_full_url" self
  let x2 ← W.call "_splittype(_)" [x1]
  let l3 ← unp W 2 x2
  W.setattr "type" self (l3.getD 0 W.none)
  let rest := l3.getD 1 W.none
  let x4 ← W.attr "type" self
  if (W.isNone x4) = true then do
    return W.none
  else do
    let x5 ← W.call "_splithost(_)" [rest]
    let l6 ← unp W 2 x5
    W.setattr "host" self (l6.getD 0 W.none)
    W.setattr "selector" self (l6.getD 1 W.none)
    let x7 ← W.attr "host" self
    let c8 ← W.truth x7
    if c8 = true then do
      let x9 ← W.attr "host" self
      let x10 ← W.call "unquote(_)" [x9]
      W.setattr "host" self x10
      return W.none
    else do
      return W.none

/-- A `Request._parse` that has the condition `self.type is None` the other way round -/
def rqParse_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_full_url" self
  let x2 ← W.call "_splittype(_)" [x1]
  let l3 ← unp W 2 x2
  W.setattr "type" self (l3.getD 0 W.none)
  let rest := l3.getD 1 W.none
  let x4 ← W.attr "type" self
  if (!(W.isNone x4)) = true then do
    let x5 ← W.attr "full_url" self
    let x6 ← W.call "'unknown url type: %r' % _" [x5]
    raise (W.exc "ValueError" [x6])
  else do
    let x7 ← W.call "_splithost(_)" [rest]
    let l8 ← unp W 2 x7
    W.setattr "host" self (l8.getD 0 W.none)
    W.setattr "selector" self (l8.getD 1 W.none)
    let x9 ← W.attr "host" self
    let c10 ← W.truth x9
    if c10 = true then do
      let x11 ← W.attr "host" self
      let x12 ← W.call "unquote(_)" [x11]
      W.setattr "host" self x12
      return W.none
    else do
      return W.none

/-- A `Request.get_method` that takes GET for empty data -/
def rqMethod_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← joined (do
    let x3 ← W.attr "data" self
    let c4 ← W.truth x3
    if c4 = true then do
      return (W.s "POST")
    else do
      return (W.s "GET"))
  let default_method := x1
  let x2 ← W.call "getattr(_, _, _)" [self, (W.s "method"), default_method]
  return x2

/-- A `Request.get_method` that takes them the other way round -/
def rqMethod_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← joined (do
    let x3 ← W.attr "data" self
    if (!W.isNone x3) = true then do
      return (W.s "GET")
    else do
      return (W.s "POST"))
  let default_method := x1
  let x2 ← W.call "getattr(_, _, _)" [self, (W.s "method"), default_method]
  return x2

/-- A `Request.get_method` that has `self.data is None` in place of `self.data is not None` -/
def rqMethod_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← joined (do
    let x3 ← W.attr "data" self
    if (W.isNone x3) = true then do
      return (W.s "POST")
    else do
      return (W.s "GET"))
  let default_method := x1
  let x2 ← W.call "getattr(_, _, _)" [self, (W.s "method"), default_method]
  return x2

/-- A `Request.get_full_url` that forgets the fragment -/
def rqGetFullUrl_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_full_url" self
  return x1

/-- A `Request.get_full_url` that gives the host -/
def rqGetFullUrl_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "host" self
  return x1

/-- A `Request.get_full_url` that has `return True` in place of `return self.full_url` -/
def rqGetFullUrl_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `Request.set_proxy` that keeps the selector -/
def rqSetProxy_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let host := a.2.1
  let type' := a.2.2
  let r1 ← joined (α := Unit) (do
    let b2 ← joined (do
      let x5 ← W.attr "type" self
      let c4 ← W.test "_ == _" [x5, (W.s "https")]
      if c4 = true then do
        let x6 ← W.attr "_tunnel_host" self
        let c7 ← W.truth x6
        return (!c7)
      else do
        return false)
    if b2 = true then do
      let x3 ← W.attr "host" self
      W.setattr "_tunnel_host" self x3
      return ()
    else do
      W.setattr "type" self type'
      return ())
  W.setattr "host" self host
  return W.none

/-- A `Request.set_proxy` that tunnels to the proxy itself -/
def rqSetProxy_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let host := a.2.1
  let type' := a.2.2
  let r1 ← joined (α := Unit) (do
    let b2 ← joined (do
      let x5 ← W.attr "type" self
      let c4 ← W.test "_ == _" [x5, (W.s "https")]
      if c4 = true then do
        let x6 ← W.attr "_tunnel_host" self
        let c7 ← W.truth x6
        return (!c7)
      else do
        return false)
    if b2 = true then do
      W.setattr "_tunnel_host" self host
      return ()
    else do
      W.setattr "type" self type'
      let x3 ← W.attr "full_url" self
      W.setattr "selector" self x3
      return ())
  W.setattr "host" self host
  return W.none

/-- A `Request.set_proxy` that does not do `self.host = host` -/
def rqSetProxy_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let host := a.2.1
  let type' := a.2.2
  let r1 ← joined (α := Unit) (do
    let b2 ← joined (do
      let x6 ← W.attr "type" self
      let c5 ← W.test "_ == _" [x6, (W.s "https")]
      if c5 = true then do
        let x7 ← W.attr "_tunnel_host" self
        let c8 ← W.truth x7
        return (!c8)
      else do
        return false)
    if b2 = true then do
      let x3 ← W.attr "host" self
      W.setattr "_tunnel_host" self x3
      return ()
    else do
      W.setattr "type" self type'
      let x4 ← W.attr "full_url" self
      W.setattr "selector" self x4
      return ())
  return W.none

/-- A `Request.has_proxy` that says the opposite -/
def rqHasProxy_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "selector" self
  let x2 ← W.attr "full_url" self
  let x3 ← W.call "_ != _" [x1, x2]
  return x3

/-- A `Request.has_proxy` that forgets the fragment -/
def rqHasProxy_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "selector" self
  let x2 ← W.attr "_full_url" self
  let x3 ← W.call "_ == _" [x1, x2]
  return x3

/-- A `Request.has_proxy` that has `return True` in place of `return self.selector == self.full_url` -/
def rqHasProxy_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `Request.add_header` that keeps the letters -/
def rqAddHeader_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  let x1 ← W.attr "headers" self
  do_ W "_[_] = _" [x1, key, val]
  return W.none

/-- A `Request.add_header` that sets an unredirected header -/
def rqAddHeader_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  let x1 ← W.attr "unredirected_hdrs" self
  let x2 ← W.call "_.capitalize()" [key]
  do_ W "_[_] = _" [x1, x2, val]
  return W.none

/-- A `Request.add_header` that does not do `self.headers[key.capitalize()] = val` -/
def rqAddHeader_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  return W.none

/-- A `Request.add_unredirected_header` that makes the letters small -/
def rqAddUnredirected_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  let x1 ← W.attr "unredirected_hdrs" self
  let x2 ← W.call "_.lower()" [key]
  do_ W "_[_] = _" [x1, x2, val]
  return W.none

/-- A `Request.add_unredirected_header` that sets a header that is sent on -/
def rqAddUnredirected_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  let x1 ← W.attr "headers" self
  let x2 ← W.call "_.capitalize()" [key]
  do_ W "_[_] = _" [x1, x2, val]
  return W.none

/-- A `Request.add_unredirected_header` that does not do `self.unredirected_hdrs[key.capitalize()] = val` -/
def rqAddUnredirected_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  return W.none

/-- A `Request.has_header` that does not look at the second dict -/
def rqHasHeader_w1 (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x2 ← W.attr "headers" self
  let c1 ← W.test "_ in _" [header_name, x2]
  return (W.bool c1)

/-- A `Request.has_header` that asks for both -/
def rqHasHeader_w2 (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← joined (do
    let x3 ← W.attr "headers" self
    let c2 ← W.test "_ in _" [header_name, x3]
    let c4 ← W.truth (W.bool c2)
    if c4 = true then do
      let x6 ← W.attr "unredirected_hdrs" self
      let c5 ← W.test "_ in _" [header_name, x6]
      return (W.bool c5)
    else do
      return (W.bool c2))
  return x1

/-- A `Request.has_header` that has `header_name not in self.headers` in place of `header_name in self.headers` -/
def rqHasHeader_w3 (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← joined (do
    let x3 ← W.attr "headers" self
    let c2 ← W.test "_ in _" [header_name, x3]
    let c4 ← W.truth (W.bool (!c2))
    if c4 = true then do
      return (W.bool (!c2))
    else do
      let x6 ← W.attr "unredirected_hdrs" self
      let c5 ← W.test "_ in _" [header_name, x6]
      return (W.bool c5))
  return x1

/-- A `Request.get_header` that does not look at the second dict -/
def rqGetHeader_w1 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let header_name := a.2.1
  let default := a.2.2.getD W.none
  let x1 ← W.attr "headers" self
  let x2 ← W.call "_.get(_, _)" [x1, header_name, default]
  return x2

/-- A `Request.get_header` that forgets the default -/
def rqGetHeader_w2 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let header_name := a.2.1
  let default := a.2.2.getD W.none
  let x1 ← W.attr "headers" self
  let x2 ← W.attr "unredirected_hdrs" self
  let x3 ← W.call "_.get(_)" [x2, header_name]
  let x4 ← W.call "_.get(_, _)" [x1, header_name, x3]
  return x4

/-- A `Request.get_header` that has `return True` in place of `return self.headers.get(header_name, self.unredirected_hdrs.get(header_name, default))` -/
def rqGetHeader_w3 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let header_name := a.2.1
  let default := a.2.2.getD W.none
  return (W.bool true)

/-- A `Request.remove_header` that keeps the unredirected header -/
def rqRemoveHeader_w1 (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← W.attr "headers" self
  do_ W "_.pop(_, _)" [x1, header_name, W.none]
  return W.none

/-- A `Request.remove_header` that wants the header to be there -/
def rqRemoveHeader_w2 (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← W.attr "headers" self
  do_ W "_.pop(_)" [x1, header_name]
  let x2 ← W.attr "unredirected_hdrs" self
  do_ W "_.pop(_, _)" [x2, header_name, W.none]
  return W.none

/-- A `Request.remove_header` that does not do `self.headers.pop(header_name, None)` -/
def rqRemoveHeader_w3 (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← W.attr "unredirected_hdrs" self
  do_ W "_.pop(_, _)" [x1, header_name, W.none]
  return W.none

/-- A `Request.header_items` that lets the unredirected header win -/
def rqHeaderItems_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "headers" self
  let x2 ← W.attr "unredirected_hdrs" self
  let x3 ← W.call "{**_, **_}" [x1, x2]
  let hdrs := x3
  let x4 ← W.call "_.items()" [hdrs]
  let x5 ← W.call "list(_)" [x4]
  return x5

/-- A `Request.header_items` that gives the names -/
def rqHeaderItems_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "unredirected_hdrs" self
  let x2 ← W.attr "headers" self
  let x3 ← W.call "{**_, **_}" [x1, x2]
  let hdrs := x3
  let x4 ← W.call "list(_)" [hdrs]
  return x4

/-- A `Request.header_items` that has `return True` in place of `return list(hdrs.items())` -/
def rqHeaderItems_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "unredirected_hdrs" self
  let x2 ← W.attr "headers" self
  let x3 ← W.call "{**_, **_}" [x1, x2]
  let hdrs := x3
  return (W.bool true)
end
end PyLean.CoreLibs.NetMod
