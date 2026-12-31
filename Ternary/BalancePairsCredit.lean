import Ternary.BalancePairsReflection

/-! Recover five further units from one simultaneous physical point. -/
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
theorem unchanged (E : Bits d) (e w : Colors d) :
    upper (chosen E e w) (observe w e)=observe w e := by
  funext i
  rw [BalanceEdges.above]
  by_cases k : chosen E e w i=true
  · obtain ⟨_,z⟩ := Bool.and_eq_true_iff.mp k
    have r : w i=e i := of_decide_eq_true z
    simp [k,observe,r]
  simp [k]

theorem credit (f : Bits d → Nat) (b : ∀ x, 1≤f x) (x : Bits d) :
    2^d+f x≤area f+1 := by
  let a := fun y => f y-1
  have z : (fun y => a y+1)=f := by
    funext y
    exact Nat.sub_add_cancel (b y)
  have p := Juniperjay.at_point a x
  have m := congrArg (area (n:=d)) z
  rw [Marshjay.add,Marshjay.const,Nat.mul_one] at m
  have := b x
  unfold a at *
  omega

theorem reserve {W : Atlas d} {g : Tables d} {i j l : Fin d}
    (h : Exact W g) (a : Locked g i j l) (E : Bits d) (e : Colors d) :
    6*2^d+5≤bill (raised W (costs g i j l) E e) := by
  let f := raised W (costs g i j l) E e
  have p (s : Six) : 2^d+costs g i j l s (observe (W s) e)≤area (f s)+1 := by
    have u := credit (f s) (fun _ => floor_one a s _) (observe (W s) e)
    simp only [f,raised,unchanged] at u
    exact u
  have r := sum_le _ _ p
  simp only [sum_add] at r
  have k := TagFormula.local_bill h i j l e
  change 6*2^d+5≤bill f
  unfold bill
  simp only [sum6] at r k ⊢
  omega

end Ternary.BalancePairs
