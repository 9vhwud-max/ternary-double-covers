import Ternary.MaskPowerPair

/-! Retain an explicit charge only at wide unguarded faces. -/
namespace Ternary.MaskBlock
open Cycle Lift
set_option maxHeartbeats 8880000
set_option maxRecDepth 8886

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSpot (prod)
open MaskSlope (frame score project)
open MaskSource (mask trace Seen Guard)
open MaskLine (price charge)
open MaskForce (save Reads)
open MaskPower (Wide)
noncomputable def loss (L : List (Box d)) (e : Colors d) (M y : Bits d) : Nat := by
  classical
  exact if Wide M ∧ ¬Guard L e M y then price L e M y bot else 0

theorem bound {L : List (Box d)} (h : Double L) (e : Colors d) (M y : Bits d) :
    2^d*price L e M y bot+area (save M (price L e M y))≤
      2*area (price L e M y)+2^d*loss L e M y := by
  classical
  have r := MaskForce.reads L e M y
  by_cases a : Wide M ∧ ¬Guard L e M y
  · rw [loss,ite_eq_left a]
    have b := Marshjay.mono _ _ (MaskForce.pay M (price L e M y))
    omega
  rw [loss,ite_eq_right a,Nat.mul_zero,Nat.add_zero]
  by_cases m : Wide M
  · have p : Guard L e M y := Classical.byContradiction fun b => a ⟨m,b⟩
    exact MaskCost.coupon (MaskLine.gate h p) (MaskForce.watch r)
  exact MaskPower.thin r m

end Ternary.MaskBlock
