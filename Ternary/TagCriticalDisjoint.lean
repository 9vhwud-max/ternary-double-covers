import Ternary.TagCriticalCommutation

/-! Disjoint locked triples cost at least three halves. -/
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
theorem eight (f : Bits d → Nat) {i j l p q z : Fin d}
    (a : Apart i j l p) (b : Apart i j l q) (c : Apart i j l z)
    {w : Int} (p1 : ∀ x, third f p q z x=w) (x : Bits d) :
    third (cube f i j l) p q z x=8*w := by
  simp only [cube,move3 _ a.2.2 b.2.2 c.2.2,move3 _ a.2.1 b.2.1 c.2.1,
    move3 _ a.1 b.1 c.1,p1]
  omega

theorem expensive {g : Tables d} {i j l p q z : Fin d}
    (u : Locked g i j l) (v : Locked g p q z)
    (a : Apart i j l p) (b : Apart i j l q) (c : Apart i j l z) (s : Six) :
    2*2^d≤8*area (g s) := by
  rw [←scale (g s) i j l]
  apply cube_pay _ p q z (floor_one u s)
  intro x
  obtain ⟨w,n,p1⟩ := v s
  rw [eight (g s) a b c p1 x]
  omega

theorem collide {g : Tables d} {i j l p q z : Fin d}
    (u : Locked g i j l) (v : Locked g p q z)
    (a : Apart i j l p) (b : Apart i j l q) (c : Apart i j l z) :
    3*2^d≤2*bill g := by
  have e := expensive u v a b c
  have m := sum_le (fun _ => 2*2^d) (fun s => 8*area (g s)) e
  rw [sum_mul 8] at m
  have k : sum6 (fun _ : Six => 2*2^d)=12*2^d := by simp only [sum6]; omega
  rw [k] at m
  unfold bill
  omega

end Ternary.TagCritical
