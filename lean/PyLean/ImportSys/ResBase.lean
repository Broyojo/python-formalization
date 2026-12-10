import PyLean.ImportSys.Base

/-!
A small effect monad over an arbitrary interpreter state, shared by the models of
`zipimporter.__repr__` (`ImportSys/ZipReprObj.lean`) and of `importlib.resources`
(`ImportSys/Resources*.lean`), CPython 3.15.2.

`RE S X β` is code that runs on the state `S` (everything the callbacks may read and change:
the heap, the file system, warnings filters, iterator positions) and returns a `β` or raises an
`X`; changes made before an exception stay.
-/

namespace PyLean.ImportSys.Rsrc

/-- Code on state `S` that returns a `β` or raises an `X`; changes made before an exception
stay. -/
def RE (S X β : Type) : Type := S → S × Except X β

variable {S X β γ : Type}

instance : Monad (RE S X) where
  pure a s := (s, .ok a)
  bind x f s :=
    match x s with
    | (s1, .ok a) => f a s1
    | (s1, .error e) => (s1, .error e)

def RE.raise (e : X) : RE S X β := fun s => (s, .error e)

/-- `try: x except <e matching p>: k e`, the handler starting from the state `x` left. -/
def RE.catchIf (p : X → Bool) (x : RE S X β) (k : X → RE S X β) : RE S X β := fun s =>
  match x s with
  | (s1, .ok a) => (s1, .ok a)
  | (s1, .error e) => if p e then k e s1 else (s1, .error e)

@[simp] theorem RE.pure_apply (a : β) (s : S) : (pure a : RE S X β) s = (s, .ok a) := rfl
@[simp] theorem RE.bind_apply (x : RE S X β) (f : β → RE S X γ) (s : S) :
    (x >>= f) s = (match x s with
      | (s1, .ok a) => f a s1
      | (s1, .error e) => (s1, .error e)) := rfl
@[simp] theorem RE.raise_apply (e : X) (s : S) : (RE.raise e : RE S X β) s = (s, .error e) := rfl
@[simp] theorem RE.catchIf_apply (p : X → Bool) (x : RE S X β) (k : X → RE S X β) (s : S) :
    RE.catchIf p x k s = (match x s with
      | (s1, .ok a) => (s1, .ok a)
      | (s1, .error e) => if p e then k e s1 else (s1, .error e)) := rfl

end PyLean.ImportSys.Rsrc
