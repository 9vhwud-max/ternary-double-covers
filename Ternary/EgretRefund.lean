import Ternary.EgretLift

/-! Retain the rank-zero slack and the integer jump in depth. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {L : List (Box 7)}

theorem curve7 (h : Double L) :
    total L (fun b => curve 7 (pairs b)) = 4374+64*dep L :=
  depth_total h (by have := seven L h; omega) (by decide +kernel)

theorem refund (h : Double L) :
    235980+2264*C L 0+568*C L 1 ≤ 2240*dep L := by
  let p := tariff 2891 1054 252 72 0
  have r : ∀ k : Fin 8, 4*high.lift.fee k.val+p k.val=35*curve 7 k.val :=
    by decide +kernel
  have y : (fun x : Box 7 => 4*high.lift.fee (pairs x)+p (pairs x)) =
      fun x => 35*curve 7 (pairs x) := by
    funext x; exact r ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩
  have t := congrArg (total L) y
  rw [total_plus,total_scale,total_scale,curve7 h] at t
  have u : total L (fun x => p (pairs x))=2891*C L 0+1054*C L 1+252*C L 2+72*C L 3 := by
    simp only [p,tariff,total_plus,total_scale,Nat.zero_mul,Nat.add_zero]
    rfl
  rw [u] at t
  have f : 95571 ≤ total L (fun x => high.lift.fee (pairs x)) := high.lift.valid L h
  have := cut7 h
  omega

theorem rise (h : Double L) :
    (C L 0=0 ∧ (C L 1=3 ∨ C L 1=5)) ∨ 108≤dep L := by
  have := refund h
  have := Hazel.base_price h
  have := Myrtle.low_mod h
  omega

end Ternary.Egret
