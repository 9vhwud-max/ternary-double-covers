import Ternary.PriceGridWorld

/-! The value of the common-input table under ternary sampling. -/
namespace Ternary.PriceGrid
open Cycle Lift
set_option maxHeartbeats 8550000
set_option maxRecDepth 8556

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
theorem price (f : Bits d → Nat) (w : Colors d) :
    world (fun x => f (observe w x))=bias f := by
  induction d with
  | zero =>
    rw [world,bias]
    apply congrArg f
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    simp only [world,split,bias]
    have a (b : Bool) := ih (fun x => f (grow b x)) (cut w)
    rcases Woodjay.letters (w 0) with z|z|z <;>
      simp (config := {decide := true}) [z,a] <;> omega

theorem balanced_sum {W : Atlas d} {g : Tables d} (c : Exact W g) (w : Colors d) :
    world (fun x => total g (observe w x))=3^d*2 := by
  have p := congrArg (world (n:=d)) (funext c)
  simp only [total,sum6,add,price,const] at p ⊢
  exact p

end Ternary.PriceGrid
