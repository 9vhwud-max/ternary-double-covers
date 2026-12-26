import Ternary.OwletLeaf

/-! All neighbours of a centre are its leaves or cost four units. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem Leaf.other_side (e : Leaf L r m i) (k : 2 ≤ d)
    (h : Punctured L r) (p : i ≠ j) :
    Leaf L r (other (other m i) j) j ∨ Paid L r (other (other m i) j) := by
  let u := other (other m i) j
  have g : freq L r u (cross r i j) = 0 := by
    have t := balance_two h p (e.odd h)
    rw [e.vanish k h p,Int.zero_add] at t
    exact t
  have t : axis u i = false := by
    unfold u;rw [away_bit _ p.symm,(toggle m i).1,e.up];rfl
  by_cases f : Leaf L r u j
  · exact Or.inl f
  refine Or.inr ⟨?_,?_⟩
  · have := parity m i
    have := parity (other m i) j
    have := e.odd h
    omega
  intro a z
  by_cases v : bid r u a = 2
  · have w : 0 < bid r u a := by omega
    have x : hue r i a ≠ 0 := by
      intro c
      have s := (bridge_active ((bridge_iff (h.clean a z)).1 c) w).1
      rw [s] at t;contradiction
    have y : hue r j a ≠ 0 := fun c => f ⟨a,z,w,(bridge_iff (h.clean a z)).1 c⟩
    have c := fixed_pair h z v i j y
    rw [g] at c
    exact False.elim ((Int.mul_ne_zero (by decide) (Int.mul_ne_zero x y)) c.symm)
  have := at_most_two k h u z
  change bid r u a ≤ 1
  omega

def Center (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  ∃ i, Leaf L r (other m i) i

def Busy (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  Center L r m ∧ 0 < pop m

theorem adjacent (k : 2 ≤ d) (h : Punctured L r) (t : Center L r m) (j : Fin d) :
    Leaf L r (other m j) j ∨ Paid L r (other m j) := by
  obtain ⟨i,z⟩ := t
  by_cases e : i = j
  · rw [← e];exact Or.inl z
  simpa only [(toggle m i).2.1] using z.other_side k h e

theorem common (k : 2 ≤ d) (h : Punctured L r)
    (a : Center L r (other m i)) (b : Center L r (other m j)) (p : i ≠ j) :
    Paid L r m := by
  have x := adjacent k h a i
  have y := adjacent k h b j
  rw [(toggle m i).2.1] at x
  rw [(toggle m j).2.1] at y
  rcases x with x|x
  · rcases y with y|y
    · exact False.elim (p (x.unique y k h))
    · exact y
  exact x

theorem downward (k : 2 ≤ d) (h : Punctured L r) (t : Center L r m)
    (e : axis m i = true) : Paid L r (other m i) := by
  rcases adjacent k h t i with a|a
  · have c := a.up
    rw [(toggle m i).1,e] at c
    contradiction
  exact a

end Ternary.Owlet
