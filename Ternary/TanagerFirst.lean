import Ternary.TanagerData

/-! The three- and five-line residual cases. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {a b c t j : Nat}

theorem zeroAt3 (D : Data 0 3 c t j) (m : 12≤c)
    (v₀ : 780≤35*c+12*t) (v₁ : c=12 → 32≤t) (v₂ : c=14 → 795≤35*c+12*t) :
    Paid 0 3 c t j := by
  by_cases z : 20≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=12 ∨ c=14 ∨ c=16 ∨ c=18 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl|rfl|rfl <;> unfold Paid <;> omega

theorem zeroAt5 (D : Data 0 5 c t j) (m : 11≤c)
    (v₀ : c=11 → 4218≤990+148*c+72*t) :
    Paid 0 5 c t j := by
  by_cases z : 17≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=11 ∨ c=13 ∨ c=15 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl|rfl <;> unfold Paid <;> omega

end Ternary.Tanager
