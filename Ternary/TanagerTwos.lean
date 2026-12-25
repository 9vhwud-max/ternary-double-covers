import Ternary.TanagerNext

/-! The two-point cases with nonzero line counts. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {a b c t j : Nat}

theorem twoAt2 (D : Data 2 2 c t j) (m : 12≤c)
    (v₀ : 4242≤858+148*c+72*t) :
    Paid 2 2 c t j := by
  by_cases z : 16≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=12 ∨ c=14 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl <;> unfold Paid <;> omega

theorem twoAt4 (D : Data 2 4 c t j) (m : 7≤c)
    (v₀ : 4194≤1254+148*c+72*t) :
    Paid 2 4 c t j := by
  by_cases z : 9≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=7 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl <;> unfold Paid <;> omega

theorem twoAt6 (D : Data 2 6 c t j) :
    Paid 2 6 c t j := by
  by_cases z : 4≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=0 ∨ c=2 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl <;> unfold Paid <;> omega

end Ternary.Tanager
