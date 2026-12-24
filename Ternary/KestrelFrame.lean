import Ternary.WillowTripod

/-! A three-direction frame, with one unselected letter on each axis. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

/-- The transverse pair is either the A pair (false) or the J pair (true). -/
def Slot (L : List (Box 6)) (q : Bool) (s t j : I) (u : Letter) :=
  match q with
  | false => ∃ a b c, Frame L s u t j a b c
  | true  => ∃ a b c, Frame L s u a b c t j

structure Block (L : List (Box 6)) (o : I → Letter) (q : Bool) (s t j : I) : Prop where
  cov : Double L
  cost : 372 ≤ depth L s + depth L t + depth L j
  fst : ∀ u, u ≠ o s → Slot L q s t j u
  snd : ∀ u, u ≠ o t → Slot L q t j s u
  thd : ∀ u, u ≠ o j → Slot L q j s t u

theorem Block.rot (h : Block L o q s t j) : Block L o q t j s :=
  ⟨h.cov,by have := h.cost; omega,h.snd,h.thd,h.fst⟩

theorem Slot.swap (h : Slot L q s t j u) : Slot L q s j t u := by
  cases q
  · obtain ⟨a,b,c,f⟩ := h
    exact ⟨a,b,c,f.ab⟩
  · obtain ⟨a,b,c,f⟩ := h
    exact ⟨a,b,c,f.ij⟩

theorem Slot.across (h : Slot L q s t j u) (d : Double L) (n : Violet.Minimum L t v) :
    Slot L q t j s v := by
  cases q
  · obtain ⟨a,b,c,f⟩ := h
    cases Violet.reverse d n f.sep.1.symm (f.side d) with
    | @side _ _ k l g => exact ⟨a,k,l,g.ab⟩
  · obtain ⟨a,b,c,f⟩ := h
    cases Violet.reverse d n f.sep.2.2.2.1.symm (f.main d) with
    | @main k l z _ g => exact ⟨k,l,z,g.ij⟩

theorem has_skip (e : many L s = 2) : ∃ a, ∀ u, u≠a → Violet.Minimum L s u := by
  obtain ⟨v,w,n,x,y⟩ := twice_iff.mpr (show 2 ≤ many L s by omega)
  have missing : ∀ v w : Letter, v≠w → ∃ a : Letter, ∀ u : Letter,
      u≠a → u=v ∨ u=w := by decide +kernel
  obtain ⟨a,p⟩ := missing v w n
  refine ⟨a,fun u e => ?_⟩
  rcases p u e with h|h
  · rw [h]; exact x
  · rw [h]; exact y

theorem build_block (h : Double L) (r : Slot L q s t j u)
    (s2 : many L s = 2) (t2 : many L t = 2) (j2 : many L j = 2) :
    ∃ o, Block L o q s t j := by
  have aux (i : I) : ∃ a, many L i=2 → ∀ v, v≠a → Violet.Minimum L i v := by
    by_cases y : many L i = 2
    · obtain ⟨a,b⟩ := has_skip y
      exact ⟨a,fun _ => b⟩
    exact ⟨0,fun k => False.elim (y k)⟩
  let o := fun i => Classical.choose (aux i)
  have ok (i) := Classical.choose_spec (aux i)
  have cost : 372 ≤ depth L s + depth L t + depth L j := by
    have := count_cost h s; have := count_cost h t; have := count_cost h j; omega
  obtain ⟨z,w⟩ := (count_axis L t).2.2 (by omega)
  refine ⟨o,h,cost,?_,?_,?_⟩
  · intro v n
    exact ((r.across h w).swap.across h (ok s s2 v n)).swap
  · exact fun v n => r.across h (ok t t2 v n)
  · exact fun v n => (r.swap.across h (ok j j2 v n)).swap

end Ternary.Kestrel
