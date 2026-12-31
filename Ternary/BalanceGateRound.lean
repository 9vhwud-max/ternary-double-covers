import Ternary.BalanceGatePreserve

/-! Parity rounds an affine aggregate strictly above nine up to ten. -/
namespace Ternary.BalanceGate
open Cycle Lift
set_option maxHeartbeats 8360000
set_option maxRecDepth 8366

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
theorem parity (g : Bits d → Nat) {i j l : Fin d} {x y : Bits d}
    (h : third g i j l x=third g i j l y) :
    (cube g i j l x+cube g i j l y)%2=0 := by
  unfold third bend slope at h
  unfold cube along
  omega

theorem even {g : Tables d} {i j l : Fin d} (a : Locked g i j l) (x y : Bits d) :
    (total (costs g i j l) x+total (costs g i j l) y)%2=0 := by
  have t (s : Six) : (costs g i j l s x+costs g i j l s y)%2=0 := by
    obtain ⟨_,_,m⟩ := a s
    exact parity _ ((m _).trans (m _).symm)
  have := t 0
  have := t 1
  have := t 2
  have := t 3
  have := t 4
  have := t 5
  simp only [total,sum6]
  omega

theorem round {g : Tables d} {i j l : Fin d} (a : Locked g i j l)
    (u : Linear (total (costs g i j l))) (b : 9*2^d<bill (costs g i j l)) :
    10*2^d≤bill (costs g i j l) := by
  have q := TagJoint.linear_bill _ u
  rw [TagMass.mass] at q
  have h := even a (fun _ => false) (fun _ => true)
  generalize total (costs g i j l) (fun _ => false)+total (costs g i j l) (fun _ => true)=k at h q
  by_cases r : k≤18
  · have := Nat.mul_le_mul_left (2^d) r
    omega
  have := Nat.mul_le_mul_left (2^d) (show 20≤k by omega)
  omega

end Ternary.BalanceGate
