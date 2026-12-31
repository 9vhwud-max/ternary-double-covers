import Ternary.TagSymmetryEnds

/-! If a square difference changes along an axis the four single slots agree there. -/
namespace Ternary.TagRelation
open Cycle Lift
set_option maxHeartbeats 7820000
set_option maxRecDepth 7826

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

def Moves (W : Atlas d) (g : Tables d) (t : Six) (i j l : Fin d) :=
  ∃ x a b, value W g i j (put x l a) t≠value W g i j (put x l b) t

theorem same_letter (W : Atlas d) (g : Tables d) (i j : Fin d) (t : Six)
    (x : Colors d) (l : Fin d) {a b : Hue} (p : a≠W t l) (q : b≠W t l) :
    value W g i j (put x l a) t=value W g i j (put x l b) t := by
  simp only [value,see_edit,p,q,decide_false]

theorem agree {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (d1 : Moves W g t i j l) (s : Six) (p : s≠u) (q : s≠v) : W s l=W t l := by
  by_cases e : s=t
  · rw [e]
  obtain ⟨x,a,b,n⟩ := d1
  apply Classical.byContradiction
  intro m
  apply n
  apply Rosejay.force (fun z => value W g i j (put x l z) t) (W t l) (W s l) (Ne.symm m)
  · exact fun _ _ z w => same_letter W g _ _ _ _ _ z w
  intro f y b1 b2
  have a1 := opposite h r c e p q (put x l f)
  have a2 := opposite h r c e p q (put x l y)
  have a3 := same_letter W g i j s x l b1 b2
  omega

end Ternary.TagRelation
