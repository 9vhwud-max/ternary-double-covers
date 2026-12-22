import Ternary.DawnFindPlane

namespace Ternary.DawnFind
open Lower CometCore

theorem windowBound {d : Nat} (L : List (Box d)) : bill L ≤ 2^d*2^d := by
  have a := census_mono 1 1 (show ∀ x, load L x ≤ 1 by intro x;unfold load;omega)
  rw [census_const,Nat.one_mul] at a
  rw [←Nat.mul_pow]
  exact a

/-- The Appendix AV support estimate holds for every nonempty rooted list
in all dimensions below the explicit obstruction, without primeness. -/
theorem below {d : Nat} {L U : List (Box d)} (hd : d ≤ 2) (h : Rooted L U)
    (p : 0 < L.length) : Safe L := by
  apply Classical.byContradiction; intro no
  obtain ⟨A,V,⟨g,v,_,_,f,k,_⟩,_⟩ := descent h p no
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp v
  have a := windowBound A
  unfold Safe at f
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl
  · simp at a f;omega
  · simp at a f;omega
  · rw [show 2^2=4 by decide] at a f
    rcases (show A.length = 3 ∨ A.length = 4 by omega) with e|e
    · have := short g e;omega
    · have := four g e;omega

/-- First possible dimension among rooted violations. -/
theorem first {d : Nat} {L U : List (Box d)} (h : Rooted L U)
    (p : 0 < L.length) (u : ¬Safe L) : 3 ≤ d := by
  apply Classical.byContradiction;intro a
  exact u (below (by omega) h p)

end Ternary.DawnFind
