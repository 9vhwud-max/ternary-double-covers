import Ternary.TagInductionCube

/-! Square and cube contrasts are paid above the common floor. -/
namespace Ternary.TagInduction
open Cycle Lift
set_option maxHeartbeats 7870000
set_option maxRecDepth 7876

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
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
theorem square_pay (f : Bits d → Nat) (p q : Fin d) (a : ∀ x, 1≤f x)
    (b : ∀ x, 4≤bend f p q x ∨ bend f p q x≤ -4) : 2*2^d≤area f := by
  have r : 8*2^d≤area (along q (along p f)) := by
    apply weight
    intro x
    have k := b x
    have e (c t : Bool) := a (put (put x q c) p t)
    have e1 := e true true
    have e2 := e true false
    have e3 := e false true
    have e4 := e false false
    unfold bend slope at k
    unfold along
    omega
  rw [Sandjay.axis,Sandjay.axis] at r
  omega

theorem cube_pay (f : Bits d → Nat) (p q z : Fin d) (a : ∀ x, 1≤f x)
    (b : ∀ x, 8≤third f p q z x ∨ third f p q z x≤ -8) : 2*2^d≤area f := by
  have r : 16*2^d≤area (cube f p q z) := by
    apply weight
    intro x
    have k := b x
    have e (w c t : Bool) := a (put (put (put x z w) q c) p t)
    have e1 := e true true true
    have e2 := e true true false
    have e3 := e true false true
    have e4 := e true false false
    have e5 := e false true true
    have e6 := e false true false
    have e7 := e false false true
    have e8 := e false false false
    unfold third bend slope at k
    unfold cube along
    omega
  rw [scale] at r
  omega

end Ternary.TagInduction
