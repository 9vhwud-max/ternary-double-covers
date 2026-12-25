import Ternary.TanagerTwos

/-! The remaining two short arithmetic progressions. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {a b c t j : Nat}

theorem fourAt3 (D : Data 4 3 c t j) :
    Paid 4 3 c t j := by
  by_cases z : 5≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=1 ∨ c=3 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl <;> unfold Paid <;> omega

theorem sixNil (D : Data 6 0 c t j) :
    Paid 6 0 c t j := by
  by_cases z : 6≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=0 ∨ c=2 ∨ c=4 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl|rfl <;> unfold Paid <;> omega

end Ternary.Tanager
