import Ternary.TagFamilyPin

/-! The two pinned values are either both nonzero or give a large sum. -/
namespace Ternary.TagGeometry
open Cycle Lift
set_option maxHeartbeats 7900000
set_option maxRecDepth 7906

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
open TagCritical (Apart move2)
open TagFamily (Pinned)
theorem collapse (f : Bits d → Nat) {i j l p q : Fin d}
    (a : Apart i j l p) (b : Apart i j l q) (m : Pinned f p q l)
    (e : l≠i) (k : l≠j) (x : Bits d) :
    bend (cube f i j l) p q x =
      4*(bend f p q (put x l true)+bend f p q (put x l false)) := by
  have r (w y z : Bool) :
      bend f p q (put (put (put x l w) j y) i z)=bend f p q (put x l w) :=
    m _ _ (by rw [other _ _ e,other _ _ k])
  simp only [cube,move2 _ a.2.2 b.2.2,move2 _ a.2.1 b.2.1,move2 _ a.1 b.1,r]
  omega

theorem split_cost (f : Bits d → Nat) {i j l p q : Fin d}
    (a : Apart i j l p) (b : Apart i j l q) (m : Pinned f p q l)
    (e : l≠i) (k : l≠j) (r : ∀ x, 1≤cube f i j l x)
    (v : ∀ x, third f p q l x≠0) :
    2*2^d≤8*area f := by
  by_cases t : ∀ x, bend f p q x≠0
  · have s := Sandjay.per_row t
    omega
  obtain ⟨y,h⟩ := show ∃ x, bend f p q x=0 from
    Classical.byContradiction fun u => t (fun x z => u ⟨x,z⟩)
  rw [←scale f i j l]
  apply square_pay _ p q r
  intro x
  rw [collapse f a b m e k x]
  have c := v x
  unfold third at c
  have z := m y (put x l (y l)) (self x l _).symm
  cases g : y l <;> rw [g] at z <;> omega

end Ternary.TagGeometry
