import PyLean.CoreLibs.Misc.Types.Model

/-! The delegating methods and properties of `types._GeneratorWrapper`. -/

namespace PyLean.CoreLibs.Misc.Types

open PyLean

/-! ### `_GeneratorWrapper` -/

variable {G V : Type}

/-- An operation on the wrapped generator. -/
inductive GenOp (V : Type) where
  | send (v : V)
  | throw (tp : V) (rest : List V)
  | close
  | next
  | giCode
  | giFrame
  | giRunning
  | giYieldfrom
  | giSuspended
  | giState

/-- The operation on the generator itself. -/
def GenOp.direct (o : GenObj G V) (g : G) : GenOp V → G × Py V
  | .send v => o.send g v
  | .throw t r => o.throw g t r
  | .close => o.close g
  | .next => o.next g
  | .giCode => o.giCode g
  | .giFrame => o.giFrame g
  | .giRunning => o.giRunning g
  | .giYieldfrom => o.giYieldfrom g
  | .giSuspended => o.giSuspended g
  | .giState => o.giState g

/-- The operation through the wrapper. -/
def GenOp.wrapped (o : GenObj G V) (w : Wrapper G) : GenOp V → Wrapper G × Py V
  | .send v => w.send o v
  | .throw t r => w.throw o t r
  | .close => w.close o
  | .next => w.next o
  | .giCode => w.giCode o
  | .giFrame => w.giFrame o
  | .giRunning => w.giRunning o
  | .giYieldfrom => w.giYieldfrom o
  | .giSuspended => w.giSuspended o
  | .giState => w.giState o

def runDirect (o : GenObj G V) : G → List (GenOp V) → List (Py V)
  | _, [] => []
  | g, op :: rest =>
    let (g, r) := op.direct o g
    r :: runDirect o g rest

def runWrapped (f : GenOp V → Wrapper G → Wrapper G × Py V) : Wrapper G → List (GenOp V) → List (Py V)
  | _, [] => []
  | w, op :: rest =>
    let (w, r) := f op w
    r :: runWrapped f w rest

/-- `_GeneratorWrapper` is transparent: for every wrapped object, of any class, and every sequence of `send`, `throw`,
`close`, `__next__` and reads of `gi_code`, `gi_frame`, `gi_running`, `gi_yieldfrom`, `gi_suspended` and `gi_state`, each
operation gives the result or exception that the same one on the object itself gives, unconverted, and is done on it
once, a read included: the object is afterwards in the state in which the same sequence on it alone leaves it. -/
def TransparentIs (f : {G V : Type} → GenObj G V → GenOp V → Wrapper G → Wrapper G × Py V) : Prop :=
  ∀ (G V : Type) (o : GenObj G V) (w : Wrapper G) (ops : List (GenOp V)),
    runWrapped (f o) w ops = runDirect o w.wrapped ops ∧
    (ops.foldl (fun w op => (f o op w).1) w).wrapped = ops.foldl (fun g op => (op.direct o g).1) w.wrapped

def WrapperTransparent : Prop := TransparentIs fun o op w => op.wrapped o w

theorem wrapper_sim (o : GenObj G V) (ops : List (GenOp V)) :
    ∀ (w : Wrapper G), runWrapped (fun op w => op.wrapped o w) w ops = runDirect o w.wrapped ops := by
  induction ops with
  | nil => intro w; rfl
  | cons op rest ih =>
    intro w
    cases op <;> exact congrArg (List.cons _) (ih _)

theorem wrapper_state (o : GenObj G V) (ops : List (GenOp V)) : ∀ (w : Wrapper G),
    (ops.foldl (fun w op => (op.wrapped o w).1) w).wrapped = ops.foldl (fun g op => (op.direct o g).1) w.wrapped := by
  induction ops with
  | nil => intro w; rfl
  | cons op rest ih =>
    intro w
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases op <;> rfl

theorem wrapperTransparent_proven : WrapperTransparent := fun _ _ o w ops => ⟨wrapper_sim o ops w, wrapper_state o ops w⟩

/-- Only the methods of the source do that: each operation has the result and the effect of the one on the object. -/
theorem transparent_unique {f : {G V : Type} → GenObj G V → GenOp V → Wrapper G → Wrapper G × Py V} (h : TransparentIs f)
    (o : GenObj G V) (op : GenOp V) (w : Wrapper G) : f o op w = op.wrapped o w := by
  obtain ⟨h1, h2⟩ := h G V o w [op]
  obtain ⟨m1, m2⟩ := wrapperTransparent_proven G V o w [op]
  have e1 := h1.trans m1.symm
  have e2 := h2.trans m2.symm
  simp only [runWrapped, List.cons.injEq, and_true] at e1
  simp only [List.foldl_cons, List.foldl_nil] at e2
  exact Prod.ext (by cases hf : (f o op w).1; cases hg : (op.wrapped o w).1; simp_all) e1

end PyLean.CoreLibs.Misc.Types
