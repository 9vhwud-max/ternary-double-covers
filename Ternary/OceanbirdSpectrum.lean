import Ternary.OceanbirdSplit

/-! The first two distinct invariant sizes. -/
namespace Ternary.Oceanbird
open Cycle Lift
set_option maxHeartbeats 6820000
set_option maxRecDepth 6826

open Rustywing Amberwing Waterdove Coppersong Fieldthrush
variable {d : Nat} {b : Tile}

def HasSize (d n : Nat) := ∃ A : List (Box d),
  Double A ∧ Symmetric (rows A) ∧ A.length=n

theorem first_two (t : 6≤d) :
    HasSize d (2*2^d) ∧ HasSize d (2*2^d+d) ∧
    ∀ m, HasSize d m → (m=2*2^d ∨ 2*2^d+d≤m) := by
  refine ⟨(optimum d t).2,second d,?_⟩
  intro m w
  obtain ⟨A,u,v,rfl⟩ := w
  rcases Finchlet.gap t u v with k|k
  · exact Or.inl k.1
  · exact Or.inr k

end Ternary.Oceanbird
