import Ternary.PriceOriginGroups

/-! A unit group supplies an actual slot. -/
namespace Ternary.PriceOrigin
open Cycle Lift
set_option maxHeartbeats 8630000
set_option maxRecDepth 8636

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
open BalanceWeight (mix faces Outside)
open BalanceMixed (Sparse)
open TagSix (Rare)
open BalanceExterior (Local)
open PriceShape (endAt fixedAt)
open PriceTemplate (low high lowerBill upperBill)
open PriceBlock (Earn Trigger twiceRead)
open TagSymmetry (Solo)
theorem member (w : Six → Hue) (f : Six → Nat) (s : Six) : f s≤bank w f (w s) := by
  have a := le (fun t => if w t=w s then f t else 0) s
  simpa only [bank,ite_true] using a

theorem active {w : Six → Hue} {f : Six → Nat} {a : Hue} (m : bank w f a=1) :
    ∃ s, w s=a ∧ f s=1 := by
  apply Classical.byContradiction
  intro n
  have h : (fun t => if w t=a then f t else 0)=(fun _ : Six => 0) := by
    funext s
    by_cases k : w s=a
    · rw [ite_eq_left k]
      have z := member w f s
      rw [k,m] at z
      exact Nat.eq_zero_of_le_zero (by
        have y : f s≠1 := fun e => n ⟨s,k,e⟩
        omega)
    exact ite_eq_right k
  rw [bank,h] at m
  simp [sum6] at m

end Ternary.PriceOrigin
