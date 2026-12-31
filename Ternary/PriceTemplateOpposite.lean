import Ternary.PriceFormSparse

/-! A low reading and its flipped special bits have a fixed total price. -/
namespace Ternary.PriceTemplate
open Cycle Lift
set_option maxHeartbeats 8600000
set_option maxRecDepth 8606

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
def low (e w : Colors d) (x : Bits d) := observe w (sample e x)

def high (e w : Colors d) (x : Bits d) := shift (special e w) (low e w x)

theorem one (e w : Colors d) (f : Bits d → Nat) (p : Flat (special e w) f) :
    area (fun x => f (low e w x))+area (fun x => f (high e w x))=2*area f := by
  let M := special e w
  let a := fun i => decide (alt (e i) false=w i)
  have q (x : Bits d) : f (low e w x)+f (high e w x)=
      f (shift a x)+f (shift (shift M a) x) := by
    have k : shift (shift M a) x=shift M (shift a x) := by
      funext i
      simp only [shift]
      cases M i <;> cases a i <;> cases x i <;> rfl
    rw [k]
    simp only [low,high,Reedjay.read_sample]
    exact (mirror M f p (shift a x)).symm
  have b := congrArg (area (n:=d)) (funext q)
  rw [Marshjay.add,Marshjay.add,translate,translate] at b
  omega

end Ternary.PriceTemplate
