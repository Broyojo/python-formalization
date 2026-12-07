import PyLean.TextLibs.EmailTokens
import PyLean.TextLibs.EmailAddr

/-!
The remainder contract (:1000-1005: each getter returns "the unparsed remainder of the input
string") for the address getters of `Lib/email/_header_value_parser.py` (CPython 3.15.2) that sit
above `get_local_part`: `get_angle_addr`, `get_name_addr`, `get_mailbox`, `get_mailbox_list`,
`get_group_list`, `get_address`. Each is refuted on its own body: `get_local_part` re-parses the
decoded text of an encoded word (`LocalPartRest`), and the decoded `;` or `>` comes back as the
remainder of the getter above it, where it ends the angle address, the mailbox list or the group
list early. `get_group` and `get_address_list` consume to the end and are not refuted here.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `_ew.decode` as CPython 3.15.2 runs it on three Q-encoded words (`=40` is `@`, `=3E` is `>`,
`=3B` is `;`): `('a@evil.com', 'utf-8', '', [])`, `('a@evil.com>', 'utf-8', '', [])` and
`('a@b;', 'utf-8', '', [])`; `ValueError` elsewhere. -/
def cfgSemi : Cfg :=
  { dec := fun s =>
      if s == S "=?utf-8?q?a=40evil.com?=" then .ok (S "a@evil.com") (S "utf-8") [] []
      else if s == S "=?utf-8?q?a=40evil.com=3E?=" then .ok (S "a@evil.com>") (S "utf-8") [] []
      else if s == S "=?utf-8?q?a=40b=3B?=" then .ok (S "a@b;") (S "utf-8") [] []
      else .caught }

theorem cfgSemi_safe : DecSafe cfgSemi := by
  intro s c m h
  simp only [cfgSemi] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h

/-- The remainder contract for a getter `g`: for every value and every `_ew.decode` that raises
only what `get_encoded_word` catches, a remainder `g` returns is a suffix of the value. -/
def RestContract (g : Cfg → Nat → Str → EPy (Tok × Str)) : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (v : Str) (t : Tok) (rest : Str), DecSafe cfg →
    g cfg n v = .ok (t, rest) → rest.isSuffixOf v = true

def AngleAddrRest : Prop := RestContract getAngleAddr
def NameAddrRest : Prop := RestContract getNameAddr
def MailboxRest : Prop := RestContract getMailbox
def MailboxListRest : Prop := RestContract getMailboxList
def GroupListRest : Prop := RestContract getGroupList
def AddressRest : Prop := RestContract getAddress

/-- The rest a getter returns on `v`, with `cfgSemi` and fuel 100. -/
def restOf (g : Cfg → Nat → Str → EPy (Tok × Str)) (v : Str) : Option (Str × Str) :=
  match g cfgSemi 100 v with
  | .ok (t, rest) => some (t.str, rest)
  | .error _ => none

theorem restContract_refute {g : Cfg → Nat → Str → EPy (Tok × Str)} {v s rest : Str}
    (h : restOf g v = some (s, rest)) (hs : rest.isSuffixOf v = false) : ¬ RestContract g := by
  intro hc
  unfold restOf at h
  split at h
  · next t r heq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have := hc cfgSemi 100 v t r cfgSemi_safe heq
    rw [hs] at this; cases this
  · cases h

/-- `<=?utf-8?q?a=40b=3B?=x>`: the addr-spec re-parses `a@b;x`, its domain stops at the decoded
`;`, and `get_angle_addr` misses its `>` (defect "missing trailing '>'") and returns `;x>`. -/
theorem angleAddr_semi :
    restOf getAngleAddr (S "<=?utf-8?q?a=40b=3B?=x>") = some (S "<a@b>", S ";x>") := by
  decide +kernel

theorem nameAddr_semi :
    restOf getNameAddr (S "<=?utf-8?q?a=40b=3B?=x>") = some (S "<a@b>", S ";x>") := by
  decide +kernel

/-- `get_mailbox` falls back to `get_addr_spec` (no angle address) and returns the decoded `>`. -/
theorem mailbox_gt :
    restOf getMailbox (S "=?utf-8?q?a=40evil.com=3E?=x") = some (S "a@evil.com", S ">x") := by
  decide +kernel

/-- The decoded `;` ends the mailbox list (:1895) and comes back as its remainder. -/
theorem mailboxList_semi :
    restOf getMailboxList (S "=?utf-8?q?a=40b=3B?=x") = some (S "a@b", S ";x") := by
  decide +kernel

theorem groupList_semi :
    restOf getGroupList (S "=?utf-8?q?a=40b=3B?=x") = some (S "a@b", S ";x") := by
  decide +kernel

theorem address_gt :
    restOf getAddress (S "=?utf-8?q?a=40evil.com=3E?=x") = some (S "a@evil.com", S ">x") := by
  decide +kernel

theorem angleAddrRest_refuted : ¬ AngleAddrRest := restContract_refute angleAddr_semi (by decide)
theorem nameAddrRest_refuted : ¬ NameAddrRest := restContract_refute nameAddr_semi (by decide)
theorem mailboxRest_refuted : ¬ MailboxRest := restContract_refute mailbox_gt (by decide)
theorem mailboxListRest_refuted : ¬ MailboxListRest := restContract_refute mailboxList_semi (by decide)
theorem groupListRest_refuted : ¬ GroupListRest := restContract_refute groupList_semi (by decide)
theorem addressRest_refuted : ¬ AddressRest := restContract_refute address_gt (by decide)

end PyLean.TextLibs.Email
