import PyLean.TextLibs.Tb.FramesSpec
import PyLean.TextLibs.Tb.CallsSpec

/-!
Bodies of `TracebackException.format_exception_only` and `format`, Lib/traceback.py:1357-1414, 1618-1716. A generator is its body with a program for `yield`. The generators that
these make are objects that a step gives, also those of the method itself for a nested exception.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O : Type} (W : World U O)

/-- The digits of an int in a text. -/
def intT (n : Int) : T := (if n < 0 then cs "-" else []) ++ dec n.natAbs
/-- `yield from o` -/
def yieldFrom (n : Nat) (yld : O → M U Unit) (o : O) : M U Unit := do
  let it ← W.call "iter(_)" [o]
  forX W (fun _ x => yld x) it n ()
/-- `[f(l) for l in o]` -/
def mapX (n : Nat) (o : O) (f : O → M U O) : M U (List O) := do
  let it ← W.call "iter(_)" [o]
  forX W (fun l x => do return l ++ [← f x]) it n []
/-- `yield from` a list -/
def yieldAll (yld : O → M U Unit) (l : List O) : M U Unit := eachX (fun _ x => yld x) l ()
/-- `3 * _depth * ' '` -/
def pad (depth : Nat) : O := W.str (List.replicate (3 * depth) 32)
/-- The notes, :1401-1410 -/
def formatNotes (n : Nat) (yld : O → M U Unit) (stk ind theme : O) : M U Unit := do
  let s ← W.test "isinstance(_, collections.abc.Sequence)" [← W.attr "__notes__" stk]
  let s ← if s = true then do pure (!(← W.test "isinstance(_, (str, bytes))" [← W.attr "__notes__" stk])) else pure false
  if s = true then
    let it ← W.call "iter(_)" [← W.attr "__notes__" stk]
    forX W (fun _ x => do
      let t ← W.call "_safe_string(_, _)" [x, W.str (cs "note")]
      yieldFrom W n yld (← W.call "_format_note(_, _, _)" [t, ind, theme])) it n ()
  else
    let x ← W.attr "__notes__" stk
    if W.isNone x = true then return ()
    else
      let t ← W.call "_safe_string(_, _, func=repr)" [← W.attr "__notes__" stk, W.str (cs "__notes__")]
      yieldFrom W n yld (← W.call "_format_note(_, _, _)" [t, ind, theme])
/-- The nested exceptions, :1412-1414 -/
def formatNested (n : Nat) (yld : O → M U Unit) (stk group colorize : O) (depth : Nat) : M U Unit := do
  let e ← W.truth (← W.attr "exceptions" stk)
  let g ← if e = true then W.truth group else pure false
  if g = true then
    let it ← W.call "iter(_)" [← W.attr "exceptions" stk]
    forX W (fun _ x => do yieldFrom W n yld (← W.call "_.format_exception_only(show_group=_, _depth=_, colorize=_)" [x, group, W.int (depth + 1), colorize])) it n ()
  else return ()
/-- `format_exception_only(*, show_group=False, _depth=0, **kwargs)`, :1357-1414 -/
def formatOnlyGen (n : Nat) (yld : O → M U Unit) (stk : O) (group colorize : Opt O) (depth : Nat) : M U Unit := do
  let colorize := colorize.getD (W.bool false)
  let group := group.getD (W.bool false)
  let theme ← themeFor W colorize
  let have_ ← W.truth (← W.attr "_have_exc_type" stk)
  if have_ = false then
    let l ← W.call "_format_final_exc_line(_, _, colorize=_)" [W.none, ← W.attr "_str" stk, colorize]
    yld (← W.call "_ + _" [pad W depth, l])
  else
    let stype ← W.attr "exc_type_str" stk
    let syn ← W.truth (← W.attr "_is_syntax_error" stk)
    if syn = false then
      if depth > 0 then
        let f ← W.call "_format_final_exc_line(_, _, insert_final_newline=_, colorize=_)" [stype, ← W.attr "_str" stk, W.bool false, colorize]
        let l ← mapX W n (← W.call "_.split(_)" [f, W.str [10]]) fun l => do W.call "_ + _" [← W.call "_ + _" [pad W depth, l], W.str [10]]
        yieldAll yld l
      else yld (← W.call "_format_final_exc_line(_, _, colorize=_)" [stype, ← W.attr "_str" stk, colorize])
    else
      let l ← mapX W n (← W.call "_._format_syntax_error(_, colorize=_)" [stk, stype, colorize]) fun l => W.call "_ + _" [pad W depth, l]
      yieldAll yld l
    formatNotes W n yld stk (pad W depth) theme
    formatNested W n yld stk group colorize depth

/-! ### `format` -/

/-- `_cause_message`, `_context_message`, :130-136 -/
def causeMessage : T := cs "\nThe above exception was the direct cause of the following exception:\n\n"
def contextMessage : T := cs "\nDuring handling of the above exception, another exception occurred:\n\n"
/-- The next exception of the chain with the message, or None, :1638-1648 -/
def chained (exc : O) : M U (Option T × O) := do
  let c ← W.attr "__cause__" exc
  if W.isNone c = false then return (some causeMessage, ← W.attr "__cause__" exc)
  else
    let x ← W.attr "__context__" exc
    let use ← if W.isNone x = true then pure false else do pure (!(← W.truth (← W.attr "__suppress_context__" exc)))
    if use = true then return (some contextMessage, ← W.attr "__context__" exc) else return (none, W.none)
/-- `while exc:`, :1637-1650 -/
def chainOf (n : Nat) (exc : O) : M U (List (Option T × O)) :=
  whileX (fun (b : O × List (Option T × O)) => do
    let t ← W.truth b.1
    if t = false then return .inr b.2
    else
      let c ← chained W b.1
      return .inl (c.2, b.2 ++ [(c.1, b.1)])) n (exc, [])
/-- `yield from _ctx.emit(x)`, and that with `margin_char` -/
def emit (n : Nat) (yld : O → M U Unit) (ctx x : O) : M U Unit := do yieldFrom W n yld (← W.call "_.emit(_)" [ctx, x])
/-- `_ctx.exception_group_depth = v + d` for the value `v` that it has -/
def deeper (ctx : O) (d : Int) : M U Unit := do W.setattr "exception_group_depth" ctx (W.int ((← W.num ".exception_group_depth" [ctx]) + d))
/-- `if exc.stack: ...`, :1658-1660, 1672-1676; `head` emits the first line. -/
def emitStack (n : Nat) (yld : O → M U Unit) (exc ctx colorize : O) (head : M U Unit) : M U Unit := do
  let s ← W.truth (← W.attr "stack" exc)
  if s = true then
    head
    emit W n yld ctx (← W.call "_.format(colorize=_)" [← W.attr "stack" exc, colorize])
  else return ()
/-- `yield _ctx.indent() + x` for a text `x` that is made of parts -/
def ruled (yld : O → M U Unit) (ctx : O) (l : List T) : M U Unit := do
  let i ← W.call "_.indent()" [ctx]
  yld (← eachX (fun a t => W.call "_ + _" [a, W.str t]) l i)
/-- A pass of `for i in range(n):`, :1686-1712 -/
def groupPass (n : Nat) (yld : O → M U Unit) (stk exc ctx chain colorize : O) (nums k : Int) (i : Nat) : M U Unit := do
  if (i : Int) = k - 1 then W.setattr "need_close" ctx (W.bool true)
  let _ ← W.num ".max_group_width" [stk]
  let truncated := decide ((i : Int) ≥ (← W.num ".max_group_width" [stk]))
  ruled W yld ctx [if i = 0 then cs "+-" else cs "  ", cs "+---------------- " ++ (if truncated = true then cs "..." else intT (i + 1)) ++ cs " ----------------\n"]
  deeper W ctx 1
  if truncated = false then
    let x ← W.call "_[_]" [← W.attr "exceptions" exc, W.int i]
    yieldFrom W n yld (← W.call "_.format(chain=_, _ctx=_, colorize=_)" [x, chain, ctx, colorize])
  else
    let rest := nums - (← W.num ".max_group_width" [stk])
    emit W n yld ctx (W.str (cs "and " ++ intT rest ++ cs " more exception" ++ (if rest > 1 then cs "s" else []) ++ [10]))
  let close ← if (i : Int) = k - 1 then do W.truth (← W.attr "need_close" ctx) else pure false
  if close = true then
    ruled W yld ctx [cs "+------------------------------------\n"]
    W.setattr "need_close" ctx (W.bool false)
  deeper W ctx (-1)
/-- One exception of the chain, :1657-1716 -/
def formatOne (n : Nat) (yld : O → M U Unit) (stk ctx chain colorize exc : O) : M U Unit := do
  if W.isNone (← W.attr "exceptions" exc) = true then
    emitStack W n yld exc ctx colorize (emit W n yld ctx (W.str (cs "Traceback (most recent call last):\n")))
    emit W n yld ctx (← W.call "_.format_exception_only(colorize=_)" [exc, colorize])
  else
    let d ← W.num ".exception_group_depth" [ctx]
    let m ← W.num ".max_group_depth" [stk]
    if d > m then emit W n yld ctx (W.str (cs "... (max_group_depth is " ++ intT (← W.num ".max_group_depth" [stk]) ++ cs ")\n"))
    else
      let top := decide ((← W.num ".exception_group_depth" [ctx]) = 0)
      if top = true then deeper W ctx 1
      emitStack W n yld exc ctx colorize (do
        yieldFrom W n yld (← W.call "_.emit(_, margin_char=_)" [ctx, W.str (cs "Exception Group Traceback (most recent call last):\n"), if top = true then W.str (cs "+") else W.none]))
      emit W n yld ctx (← W.call "_.format_exception_only(colorize=_)" [exc, colorize])
      let nums ← W.num "len(_)" [← W.attr "exceptions" exc]
      let w ← W.num ".max_group_width" [stk]
      let k ← if nums ≤ w then pure nums else do pure ((← W.num ".max_group_width" [stk]) + 1)
      W.setattr "need_close" ctx (W.bool false)
      eachX (fun _ i => groupPass W n yld stk exc ctx chain colorize nums k i) (List.range k.toNat) ()
      if top = true then
        let d ← W.num ".exception_group_depth" [ctx]
        if d = 1 then W.setattr "exception_group_depth" ctx (W.int 0) else raise (.assertionError "")
/-- `format(*, chain=True, _ctx=None, **kwargs)`, :1618-1716 -/
def formatGen (n : Nat) (yld : O → M U Unit) (stk : O) (chain ctx colorize : Opt O) : M U Unit := do
  let colorize := colorize.getD (W.bool false)
  let chain := chain.getD (W.bool true)
  let ctx ← if W.isNone (ctx.getD W.none) = true then W.call "_ExceptionPrintContext()" [] else pure (ctx.getD W.none)
  let c ← W.truth chain
  let l ← if c = true then chainOf W n stk else pure [(none, stk)]
  eachX (fun _ p => do
    match p.1 with
    | some m => emit W n yld ctx (W.str m)
    | none => pure ()
    formatOne W n yld stk ctx chain colorize p.2) l.reverse ()
end
end PyLean.TextLibs.Tb
