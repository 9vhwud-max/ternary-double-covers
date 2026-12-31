import Ternary.TagFlatEquations

/-! Two distinct readers determine the joint contrast. -/
namespace Ternary.TagObstruction
open Cycle Lift
set_option maxHeartbeats 8040000
set_option maxRecDepth 8046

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
def joint (W : Atlas d) (g : Tables d) (i j : Fin d) (u v : Six) (x : Colors d) :=
  value W g i j x u+value W g i j x v

theorem fixed {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W)
    {i j : Fin d} {a b : Hue} {u v : Six}
    (p : Block (occ W i j) a b) (t : Synchronized W i j a b u v)
    (x y : Colors d) :
    joint W g i j u v x=joint W g i j u v y := by
  apply everywhere (joint W g i j u v) _ x y
  intro l z a1 a2
  obtain ⟨s,su,sv,_⟩ := TagGap.spare u v u v u
  obtain ⟨r,e,_,m⟩ := pair_only (h l) (W s l)
  obtain ⟨w,wu,wv,r1,r2,_⟩ := TagGap.spare u v r e u
  have d1 : W s l≠W w l := fun q => ((m w).mp q.symm).elim r1 r2
  have constant (k : Six) (k1 : k≠u) (k2 : k≠v) (a' b' : Hue)
      (p1 : a'≠W k l) (p2 : b'≠W k l) :
      joint W g i j u v (put z l a')=joint W g i j u v (put z l b') := by
    have m1 := TagFlat.equation c h p t k k1 k2 (put z l a')
    have m2 := TagFlat.equation c h p t k k1 k2 (put z l b')
    have m3 := TagRelation.same_letter W g i j k z l p1 p2
    unfold joint
    omega
  exact Rosejay.force (fun a' => joint W g i j u v (put z l a'))
    _ _ d1 (constant s su sv) (constant w wu wv) _ _

end Ternary.TagObstruction
