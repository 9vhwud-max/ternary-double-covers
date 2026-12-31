import Ternary.BalanceWeightLower

/-! A change of variables for two independent Boolean arguments. -/
namespace Ternary.BalanceFloor
open Cycle Lift
set_option maxHeartbeats 8150000
set_option maxRecDepth 8156

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (mix Outside faces)
theorem twist (E x y : Bits d) :
    mix E (shift y x) y=shift (mix E x (fun _ => false)) y := by
  funext i
  cases a : E i <;> cases b : x i <;> cases c : y i <;> simp [mix,shift,a,b,c]

theorem mix_sum (E : Bits d) (f : Bits d → Nat) :
    area (fun x => area (fun y => f (mix E x y)))=2^d*area f := by
  have r (y : Bits d) :
      area (fun x => f (mix E x y))=
      area (fun x => f (shift (mix E x (fun _ => false)) y)) := by
    simpa only [twist] using (translate y (fun x => f (mix E x y))).symm
  rw [Marshjay.commute (fun x y => f (mix E x y))]
  simp only [r]
  rw [Marshjay.commute (fun y x => f (shift (mix E x (fun _ => false)) y))]
  simp only [translate,Marshjay.const]

end Ternary.BalanceFloor
