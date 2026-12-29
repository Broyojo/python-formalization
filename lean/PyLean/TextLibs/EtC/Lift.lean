import PyLean.TextLibs.EtC.Parser

/-! A world without parsers as a world with parsers, for the test and for the small world of the wrong functions -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type}
def downW (s : SP ω) : S ω := { el := s.el, it := s.it, tb := s.tb, next := s.next, reprs := s.reprs, w := s.w.w }
def upW (s : S ω) (ps : Obj → Option XP) : SP ω := { el := s.el, it := s.it, tb := s.tb, next := s.next, reprs := s.reprs, w := ⟨ps, s.w⟩ }
def lift {α : Type} (m : M ω α) : M (PW ω) α := fun s => let (r, t) := m (downW s); (r, upW t s.w.ps)
def liftX (B : XIO ω) : XIO (PW ω) where
  none := B.none
  emptyStr := B.emptyStr
  elementType := B.elementType
  tpName := B.tpName
  nameOfType := B.nameOfType
  fullName := B.fullName
  isAnyDict := B.isAnyDict
  isDict := B.isDict
  isDictExact := B.isDictExact
  isList := B.isList
  isListExact := B.isListExact
  isStr := B.isStr
  isStrExact := B.isStrExact
  isBytes := B.isBytes
  chars := B.chars
  dictAt := fun d w => B.dictAt d w.w
  listAt := fun d w => B.listAt d w.w
  newDict := lift B.newDict
  newList := fun l => lift (B.newList l)
  newTuple := fun l => lift (B.newTuple l)
  newStr := fun t => lift (B.newStr t)
  buildDict := fun l => lift (B.buildDict l)
  copyDict := fun d => lift (B.copyDict d)
  copyAsDict := fun d => lift (B.copyAsDict d)
  update := fun a b => lift (B.update a b)
  popAttrib := fun a => lift (B.popAttrib a)
  dictGet := fun a b => lift (B.dictGet a b)
  dictSet := fun a b c => lift (B.dictSet a b c)
  dictKeys := fun a => lift (B.dictKeys a)
  dictItems := fun a => lift (B.dictItems a)
  join := fun a b => lift (B.join a b)
  eq := fun a b => lift (B.eq a b)
  truth := fun a => lift (B.truth a)
  repr := fun a => lift (B.repr a)
  address := B.address
  warn := fun a b c => lift (B.warn a b c)
  path := fun a b => lift (B.path a b)
  isIndex := B.isIndex
  isSlice := B.isSlice
  asSsize := fun a => lift (B.asSsize a)
  unpack := fun a => lift (B.unpack a)
  fast := fun a b => lift (B.fast a b)
  append := fun a b => lift (B.append a b)
  enter := fun a => lift (B.enter a)
  leave := fun s => upW (B.leave (downW s)) s.w.ps
  unique := fun a s => B.unique a (downW s)
  deepcopy := B.deepcopy
  call := fun a b => lift (B.call a b)
  idOf := fun a => lift (B.idOf a)
  basicSize := B.basicSize
  getAttr := fun a b => lift (B.getAttr a b)
  setAttr := fun a b c => lift (B.setAttr a b c)
  plus := fun a b => lift (B.plus a b)
  extend := fun a b => lift (B.extend a b)
  method := fun a b c => lift (B.method a b c)
  isBytesExact := B.isBytesExact
  grow := fun a b => lift (B.grow a b)
  isCallable := B.isCallable
  factories := fun w => B.factories w.w
  setCommentFactory := fun a w => { w with w := B.setCommentFactory a w.w }
  setPiFactory := fun a w => { w with w := B.setPiFactory a w.w }
  isBuilder := B.isBuilder
  names := fun w => B.names w.w
  setNames := fun a w => { w with w := B.setNames a w.w }
  decode := fun a => lift (B.decode a)
  shown := B.shown
  errorString := B.errorString
  newInt := fun a => lift (B.newInt a)
  newError := fun a => lift (B.newError a)
  hasDoctype := lift B.hasDoctype
  position := fun w => B.position w.w
end PyLean.TextLibs.EtC
