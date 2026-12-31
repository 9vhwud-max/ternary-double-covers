import Ternary.BalanceTotalSwap

/-! The two chosen letters pay equal total charges on their line. -/
namespace Ternary.BalanceTotal
open Cycle Lift
set_option maxHeartbeats 8220000
set_option maxRecDepth 8226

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
theorem zero {W : Atlas d} {E : Bits d} {e r : Colors d} (g : Tables d)
    {i : Fin d} (b : E i=false) (x : Colors d) :
    line W g E e r x i=0 := by
  have n (s : Six) : Mark E e r (W s) i≠true :=
    fun m => Bool.false_ne_true (b.symm.trans ((marked _ _ _ _ _).mp m).1)
  simp [line,fee,term,n,sum6]

theorem same_line {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (p : Affine W g E e r) (z : Exhausted W g E e r)
    (x : Colors d) (i : Fin d) :
    line W g E e r (put x i (e i)) i=line W g E e r (put x i (r i)) i := by
  cases b : E i
  · rw [zero _ b,zero _ b]
  let a := put x i (e i)
  let y := put x i (r i)
  have k : (fun s => g s (observe (W s) a)+fee W g E e r y s i)=
      (fun s => g s (observe (W s) y)+fee W g E e r a s i) :=
    funext (each p z x b)
  have h := congrArg sum6 k
  rw [sum_add,sum_add,c a,c y] at h
  exact (Nat.add_left_cancel h).symm

end Ternary.BalanceTotal
