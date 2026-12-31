import Ternary.PriceOriginMember

/-! Separate the off and on groups in an actual ternary line. -/
namespace Ternary.PriceTerm
open Cycle Lift
set_option maxHeartbeats 8640000
set_option maxRecDepth 8646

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
open PriceOrigin (bank)
def live (W : Atlas d) (g : Tables d) (x : Colors d) (s : Six) :=
  g s (observe (W s) x)

def side (W : Atlas d) (g : Tables d) (x : Colors d) (i : Fin d) (b : Bool) (s : Six) :=
  g s (put (observe (W s) x) i b)

def group (W : Atlas d) (g : Tables d) (x : Colors d) (i : Fin d) (b : Bool) :=
  bank (fun s => W s i) (side W g x i b)

theorem read (W : Atlas d) (g : Tables d) (x : Colors d) (i : Fin d) (s : Six) (u : Hue) :
    live W g (put x i u) s=side W g x i (decide (u=W s i)) s := by
  simp only [live,side,see_edit]

theorem tally {W : Atlas d} {g : Tables d} (h : Exact W g)
    (x : Colors d) (i : Fin d) (a : Hue) :
    2+group W g x i false a=sum6 (side W g x i false)+group W g x i true a := by
  rw [←h (put x i a)]
  unfold group bank
  rw [←sum_add,←sum_add]
  apply congrArg sum6
  funext s
  by_cases e : W s i=a
  · simp [side,see_edit,e,Nat.add_comm]
  simp [side,see_edit,e,Ne.symm e]

end Ternary.PriceTerm
