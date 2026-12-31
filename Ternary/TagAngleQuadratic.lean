import Ternary.TagAngleScale

/-! The whole common-input table is quadratic. -/
namespace Ternary.TagAngle
open Cycle Lift
set_option maxHeartbeats 8050000
set_option maxRecDepth 8056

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
open TagObstruction (Pattern)
theorem quadratic {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W) :
    Quad (total g) := by
  intro i j _ x y
  rcases TagPairs.dichotomy h i j with r | ⟨a,b,p⟩
  · rw [TagMass.missing c h r,TagMass.missing c h r]
  obtain ⟨u,v,k,z⟩ := TagObstruction.pattern c h p
  rw [scale z,scale z]

theorem alternative {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W) :
    Linear (total g) ∨ ∃ i j u v k, i≠j ∧ k≠0 ∧ Pattern g i j u v k := by
  by_cases t : ∃ i j u v k, i≠j ∧ k≠0 ∧ Pattern g i j u v k
  · exact .inr t
  left
  intro i j n y
  rcases TagPairs.dichotomy h i j with r | ⟨a,b,p⟩
  · exact TagMass.missing c h r y
  obtain ⟨u,v,k,z⟩ := TagObstruction.pattern c h p
  have e : k=0 := Classical.byContradiction fun w => t ⟨i,j,u,v,k,n,w,z⟩
  rw [scale z,e,Int.mul_zero]

end Ternary.TagAngle
