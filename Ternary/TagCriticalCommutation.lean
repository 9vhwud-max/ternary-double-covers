import Ternary.TagInductionPayment

/-! Summing along one bit commutes with differences in other bits. -/
namespace Ternary.TagCritical
open Cycle Lift
set_option maxHeartbeats 7880000
set_option maxRecDepth 7886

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
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
theorem move1 (f : Bits d → Nat) {p i : Fin d} (a : p≠i) (x : Bits d) :
    slope (along i f) p x =
      slope f p (put x i true)+slope f p (put x i false) := by
  simp only [slope,along,swap _ a]
  omega

theorem move2 (f : Bits d → Nat) {p q i : Fin d} (a : p≠i) (b : q≠i) (x : Bits d) :
    bend (along i f) p q x =
      bend f p q (put x i true)+bend f p q (put x i false) := by
  simp only [bend,move1 f a,swap _ b]
  omega

theorem move3 (f : Bits d → Nat) {p q z i : Fin d} (a : p≠i) (b : q≠i) (c : z≠i)
    (x : Bits d) :
    third (along i f) p q z x =
      third f p q z (put x i true)+third f p q z (put x i false) := by
  simp only [third,move2 f a b,swap _ c]
  omega

def Apart (i j l p : Fin d) := p≠i ∧ p≠j ∧ p≠l

theorem commute (f : Bits d → Nat) {i j l p q : Fin d}
    (a : Apart i j l p) (b : Apart i j l q) (c : ∀ x, bend f p q x=0) (x : Bits d) :
    bend (cube f i j l) p q x=0 := by
  simp only [cube,move2 _ a.2.2 b.2.2,move2 _ a.2.1 b.2.1,
    move2 _ a.1 b.1,c,Int.add_zero]

end Ternary.TagCritical
