import Ternary.TanagerFirst

/-! Two further line counts and the shifted point case. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {a b c t j : Nat}

theorem zeroAt7 (D : Data 0 7 c t j) (m : 6≤c) :
    Paid 0 7 c t j := by
  by_cases z : 10≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=6 ∨ c=8 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl <;> unfold Paid <;> omega

theorem zeroAt9 (D : Data 0 9 c t j) :
    Paid 0 9 c t j := by
  by_cases z : 5≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=1 ∨ c=3 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl <;> unfold Paid <;> omega

theorem twoNil (D : Data 2 0 c t j) (m : 15≤c)
    (v₀ : 770≤30*c+12*t) :
    Paid 2 0 c t j := by
  by_cases z : 21≤c
  · apply D.safe <;> omega
  have u := D.ab
  have e : c=15 ∨ c=17 ∨ c=19 := by omega
  rcases D with ⟨_,p,q,r,s,v,w⟩
  rcases e with rfl|rfl|rfl <;> unfold Paid <;> omega

end Ternary.Tanager
