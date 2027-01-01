import Ternary.FreesiaCubeCount

/-! The first three exponents admit closed forms. -/
namespace Ternary.FreesiaCube
open Cycle Lift
set_option maxHeartbeats 17320000
set_option maxRecDepth 17326

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
open FreesiaMix
open FreesiaQuotient
open FreesiaPower
theorem three (c : Nat) :
    rank 3 c=(c^4+1)*((c^(2*(c^4+1))+1)*2) := by
  rw [rank,two]
  change (c^4+1)*(((c^(c^4+1))^2+1)*2)=_
  rw [← Nat.pow_mul,Nat.mul_comm (c^4+1) 2]

theorem first_values :
    rank 1 2=2 ∧ rank 2 2=10 ∧ rank 3 2=584115552290 := by
  rw [(row_one _).1,two,three]
  decide

end Ternary.FreesiaCube
