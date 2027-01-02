import Ternary.JasmineMarginMargin

/-! Simultaneous choice of the deviation, width and reserve. -/
namespace Ternary.JasmineTransfer
open Cycle Lift
set_option maxHeartbeats 19270000
set_option maxRecDepth 19276

variable {q n j c r D : Nat}
open JasmineRounding
open JasmineMargin JasmineJoint
open Lower Chart FuchsiaSpread
variable {A : List (Box n)} {x : Window n}
theorem choose (p : 0<j) (w : 2≤q) (h : (12*q)^2*j≤n) :
    ∃ r c : Nat, 0<r ∧ n≤j*r^2 ∧ 0<c ∧ q*(r*(j+j)+c)≤n ∧
      n+(r*(j+j)+c)≤2*(q*c) := by
  obtain ⟨r,t,m,a⟩ := fit (by omega) p h
  obtain ⟨u,b,z⟩ := bounds (show 0<4*q by omega) (3*n)
  exact ⟨r,_,t,m,u,margin p w h a b z⟩

end Ternary.JasmineTransfer
