import Ternary.LantanaRatioSchedule

/-! The moment order is twice the recursively computed ratio. -/
namespace Ternary.LantanaCoupon
open Cycle Lift
set_option maxHeartbeats 19900000
set_option maxRecDepth 19906

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio

theorem plan_power (c n : Nat) : LantanaBound.power (plan c n)=2*ratio c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plan,LantanaBound.power,ih,ratio,LantanaRatio.loadAt]
    ac_rfl

end Ternary.LantanaCoupon
