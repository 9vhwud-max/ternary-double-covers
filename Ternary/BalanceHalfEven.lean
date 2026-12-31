import Ternary.BalanceHalfOff

/-! Off both marks the line charge is even. -/
namespace Ternary.BalanceHalf
open Cycle Lift
set_option maxHeartbeats 8230000
set_option maxRecDepth 8236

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
open BalanceLift (Exhausted line fee)
def halfLine (W : Atlas d) (g : Tables d) (E : Bits d) (e r : Colors d)
    (x : Colors d) (i : Fin d) :=
  line W g E e r (put x i (e i)) i

theorem even {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (m : Valid E e r) (p : Affine W g E e r)
    (z : Exhausted W g E e r) (x : Colors d) (i : Fin d)
    (a : x i≠e i) (b : x i≠r i) :
    line W g E e r x i=halfLine W g E e r x i+halfLine W g E e r x i := by
  have t := congrArg sum6 (funext (split_charge (W:=W) g m x i a b))
  rw [sum_add] at t
  change line W g E e r x i=halfLine W g E e r x i+
    line W g E e r (put x i (r i)) i at t
  rw [←BalanceTotal.same_line c p z x i] at t
  exact t

end Ternary.BalanceHalf
