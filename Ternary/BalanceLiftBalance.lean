import Ternary.BalanceLiftDecompose

/-! Charges across axes add to two at every actual point. -/
namespace Ternary.BalanceLift
open Cycle Lift
set_option maxHeartbeats 8210000
set_option maxRecDepth 8216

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
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
open BalanceEdges (term coeff above high high_same)
def fee (W : Atlas d) (g : Tables d) (E : Bits d) (e r : Colors d)
    (x : Colors d) (s : Six) :=
  term (Mark E e r (W s)) (g s) (observe (W s) x)

def line (W : Atlas d) (g : Tables d) (E : Bits d) (e r : Colors d)
    (x : Colors d) (i : Fin d) :=
  sum6 (fun s => fee W g E e r x s i)

theorem balance {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (p : Affine W g E e r) (z : Exhausted W g E e r) (x : Colors d) :
    tallyD (line W g E e r x)=2 := by
  have a : (fun s => g s (observe (W s) x))=
      (fun s => tallyD (fee W g E e r x s)) :=
    funext fun s => expand (p s) (z s) _
  have b := c x
  rw [a,BalanceParity.six] at b
  exact b

end Ternary.BalanceLift
