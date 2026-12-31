import Ternary.BalanceEndRegular

/-! An exterior mask gives a reflected ten-unit sample. -/
namespace Ternary.BalancePairs
open Cycle Lift
set_option maxHeartbeats 8380000
set_option maxRecDepth 8386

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
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagRelation (Moves Shape same_letter)
open TagChoice (third read3 compare)
open TagRank (Locked)
open TagSymmetry (Exclusive)
open TagMap (Triple)
open TagInduction (cube base floor_one)
open TagCritical (Apart)
open TagFamily (Pinned)
open BalanceExterior (Local)
open BalancePolar (Silent)
open BalanceShared (Corner same shape duo)
open BalanceZero (exclusive locked)
open BalanceWeight (mix freeze faces Outside)
open TagFormula (costs fill)
open TagAngle (Linear)
open Fernjay (erase mirror)
open Sandjay (along)
open BalanceSlice (Frame)
open BalanceGate (Free)
open BalanceFloor (chosen)
open BalanceCharge (projected)
open BalanceCost (upper)
open TagSix (Rare)
open BalanceMixed (Sparse)
def raised (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d) : Tables d :=
  fun s y => g s (upper (chosen E e (W s)) y)

theorem mirror_bill {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    (a : ∀ s, Flat (chosen E e (W s)) (g s)) :
    bill (projected W g E e)+bill (raised W g E e)=2*bill g := by
  rw [bill,bill,bill,←sum_add,←sum_mul]
  apply congrArg sum6
  funext s
  have m := congrArg (area (n:=d)) (funext (mirror _ _ (a s)))
  rw [Marshjay.add,Marshjay.add,translate] at m
  unfold projected raised upper
  omega

theorem paid (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d)
    (p : ∀ x, 10*2^d≤bill (faces W g E x)) :
    10*2^d≤bill (projected W g E e) := by
  have t := mono (fun _ => 10*2^d) (fun x => bill (faces W g E (sample e x)))
    (fun _ => p _)
  rw [Marshjay.const,BalanceCharge.charge] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos d)

end Ternary.BalancePairs
