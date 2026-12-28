import PyLean.CoreLibs.ValMod.HostLaws

/-! Wrong functions of a request -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)

theorem hostPart_eq {n h : T} (hh : HostPart n h) : h = lower (cutPort n) := by
  rcases hh with ⟨a, d, e, h1, h2, h3, h4, rfl⟩ | ⟨h1, rfl⟩
  · have ht := (tailNum_iff (c := 58) (by decide) n a.length).2 ⟨a, d, e, h1, rfl, h2, h3, h4⟩
    unfold cutPort; rw [ht]; dsimp only
    congr 1
    have hi : n.take a.length = a := by rw [h1]; simp
    rw [hi]; congr 1
    rcases h4 with rfl | rfl
    · rw [ite_eq_right]
      intro h6
      rw [h1, List.append_nil, List.getLast?_append, List.getLast?_cons] at h6
      cases h7 : d.getLast? with
      | none => exact h2 (by simpa using h7)
      | some x => rw [h7] at h6; simp at h6; subst h6; exact absurd (h3 10 (List.mem_of_getLast? h7)) (by decide)
    · rw [ite_eq_left]; rw [h1]; simp [List.getLast?_append, List.getLast?_cons]
  · unfold cutPort
    cases h : tailNum 58 n with
    | none => rfl
    | some i => exact absurd ((endsNum_iff (c := 58) (by decide) n).2 (by rw [h]; rfl)) h1
abbrev nf0 : T → T := id
abbrev ip0 : T → Option Bool := fun _ => none
def rq (u h o : String) (x : Option String) : Req := ⟨cs u, cs h, cs o, x.map cs⟩
def onR (g : Req → V) : Req → M Unit V V := fun r => pure (g r)
def rHost : Req := rq "http://Ex.com:80/" "Ex.com:80" "a.ex.com" none
def rHdr : Req := rq "/a" "" "b" (some "H.org:8")

/-- With the port; not in lower case; without the header Host -/
theorem reqHost_w1 : ¬RequestHostLaw nf0 ip0 (onR fun r => .str (lower (authority r))) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () rHost; rw [hostPart_eq h1] at h2; exact absurd (congrArg gotT h2) (by decide)
theorem reqHost_w2 : ¬RequestHostLaw nf0 ip0 (onR fun r => .str (cutPort (authority r))) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () rHost; rw [hostPart_eq h1] at h2; exact absurd (congrArg gotT h2) (by decide)
theorem reqHost_w3 : ¬RequestHostLaw nf0 ip0 (onR fun r => .str (lower (cutPort (netlocOf r.url)))) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () rHdr; rw [hostPart_eq h1] at h2; exact absurd (congrArg gotT h2) (by decide)
def gotP : R Unit → Option (T × T) := fun r => match got r with | .tup [.str a, .str b] => some (a, b) | _ => none
/-- Never `.local`; always `.local`; `.local` for the first host too -/
theorem effHost_w1 : ¬EffHostLaw nf0 ip0 (onR fun r => .tup [.str (hostOf r), .str (hostOf r)]) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () (rq "http://loc/" "" "" none); rw [hostPart_eq h1] at h2; exact absurd (congrArg gotP h2) (by decide)
theorem effHost_w2 : ¬EffHostLaw nf0 ip0 (onR fun r => .tup [.str (hostOf r), .str (hostOf r ++ cs ".local")]) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () rHost; rw [hostPart_eq h1] at h2; exact absurd (congrArg gotP h2) (by decide)
theorem effHost_w3 : ¬EffHostLaw nf0 ip0 (onR fun r => let h := if dot ∈ hostOf r then hostOf r else hostOf r ++ cs ".local"; .tup [.str h, .str h]) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () (rq "http://loc/" "" "" none); rw [hostPart_eq h1] at h2; exact absurd (congrArg gotP h2) (by decide)
/-- Not escaped; without the slash; with the query -/
theorem path_w1 : ¬RequestPathLaw nf0 ip0 (onR fun r => .str (slashed (pathOf r.url))) := fun h => absurd (congrArg gotT (h () (rq "http://h/a b" "" "" none) (clean_of (by decide)))) (by decide)
theorem path_w2 : ¬RequestPathLaw nf0 ip0 (onR fun r => .str (escaped (utf8 (pathOf r.url)))) := fun h => absurd (congrArg gotT (h () (rq "http://h" "" "" none) (clean_of (by decide)))) (by decide)
theorem path_w3 : ¬RequestPathLaw nf0 ip0 (onR fun r => .str (slashed (escaped (utf8 (pathOf r.url ++ (match (TextLibs.Url.splitPure r.url true).2.2.2.1 with | some q => 63 :: q | none => [])))))) := fun h =>
  absurd (congrArg gotT (h () (rq "http://h/a?b" "" "" none) (clean_of (by decide)))) (by decide)
/-- Always 80; the text after the colon whatever it is; None without a colon -/
theorem port_w1 : ¬RequestPortLaw (onR fun _ => .str (cs "80")) := fun h => absurd (congrArg gotT ((h () (rq "" "h:81" "" none)).2 (cs "h") (cs "81") (by decide) (by decide))) (by decide)
theorem port_w2 : ¬RequestPortLaw (onR fun r => if 58 ∈ r.host then .str (r.host.dropWhile (· ≠ 58)).tail else .str (cs "80")) := fun h => absurd (congrArg gotT ((h () (rq "" "h:x" "" none)).2 (cs "h") (cs "x") (by decide) (by decide))) (by decide)
theorem port_w3 : ¬RequestPortLaw (onR fun r => if 58 ∈ r.host then .str (r.host.dropWhile (· ≠ 58)).tail else .none) := fun h => absurd (congrArg gotT ((h () (rq "" "h" "" none)).1 (by decide))) (by decide)
/-- The opposite; the host of the origin and not its reach; only equal hosts -/
theorem third_w1 : ¬ThirdPartyLaw nf0 ip0 (onR fun r => .bool (decide (Matches isIp (lower (hostOf r)) (lower (reachOf r.origin))))) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () (rq "http://b.ex.com/" "" "a.ex.com" none); rw [hostPart_eq h1] at h2; exact absurd (congrArg gotB h2) (by decide)
theorem third_w2 : ¬ThirdPartyLaw nf0 ip0 (onR fun r => .bool (decide ¬Matches isIp (lower (hostOf r)) (lower r.origin))) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () (rq "http://b.ex.com/" "" "a.ex.com" none); rw [hostPart_eq h1] at h2; exact absurd (congrArg gotB h2) (by decide)
theorem third_w3 : ¬ThirdPartyLaw nf0 ip0 (onR fun r => .bool (lower (hostOf r) != lower (reachOf r.origin))) := fun h => by
  obtain ⟨x, h1, h2⟩ := h () (rq "http://b.ex.com/" "" "a.ex.com" none); rw [hostPart_eq h1] at h2; exact absurd (congrArg gotB h2) (by decide)
end PyLean.CoreLibs.ValMod
