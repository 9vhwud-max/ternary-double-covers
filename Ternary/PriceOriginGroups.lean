import Ternary.PriceBlockTrigger

/-! Sum the six entries in their three label groups. -/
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
def bank (w : Six → Hue) (f : Six → Nat) (a : Hue) :=
  sum6 (fun s => if w s=a then f s else 0)

theorem one (w : Six → Hue) (f : Six → Nat) {s : Six}
    (p : ∀ t, t≠s → w t≠w s) : bank w f (w s)=f s := by
  have b : (fun t => if w t=w s then f t else 0)=(fun t => if t=s then f s else 0) := by
    funext t
    by_cases n : t=s
    · subst t; simp
    simp [n,p t n]
  rw [bank,b,one6]

theorem partition (w : Six → Hue) (f : Six → Nat) :
    bank w f 0+bank w f 1+bank w f 2=sum6 f := by
  unfold bank
  rw [←sum_add,←sum_add]
  apply congrArg sum6
  funext s
  rcases Woodjay.letters (w s) with h|h|h <;> simp [h]

theorem le (f : Six → Nat) (s : Six) : f s≤sum6 f := by
  rcases six_cases s with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [sum6] <;> omega

end Ternary.PriceOrigin
