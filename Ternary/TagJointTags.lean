import Ternary.TagAngleQuadratic

/-! Emitting a table preserves its tag word and its strict bound. -/
namespace Ternary.TagJoint
open Cycle Lift
set_option maxHeartbeats 8060000
set_option maxRecDepth 8066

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
open TagAngle (Quad Linear)
open TagCounting (emit)
theorem head {w : Colors (d+1)} {s : Side} (r : Amberwing.tag s=w 0)
    {b : Box d} (e : word b=Marshjay.cut w) :
    word (d:=d+1) (s,b)=w := by
  funext i
  cases i using Fin.cases with
  | zero => exact r
  | succ i => exact congrFun e i

theorem emitted (w : Colors d) (f : Bits d → Nat) (b : Box d)
    (p : b∈emit w f) : word b=w := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    rw [emit,List.mem_append] at p
    rcases p with p|p
    · obtain ⟨c,k,rfl⟩ := List.mem_map.mp p
      exact head rfl (ih _ _ c k)
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp p
    exact head rfl (ih _ _ c k)

theorem strict {W : Atlas d} {g : Tables d} (c : Exact W g) (h : Balanced W) :
    2^d<bill g := by
  let L := fun t => emit (W t) (g t)
  let A := L 0 ++ L 1 ++ L 2 ++ L 3 ++ L 4 ++ L 5
  have e : Double A := by
    intro x
    obtain ⟨y,rfl⟩ := TagCounting.surj x
    simp only [A,count_join,L,TagCounting.works]
    exact c y
  have p : Bronzejay.Uses A W := by
    intro b m
    have k (s : Six) (q : b∈L s) : ∃ t, word b=W t := ⟨s,emitted _ _ _ q⟩
    simp only [A,List.mem_append] at m
    rcases m with (((((m|m)|m)|m)|m)|m) <;> exact k _ m
  have r := Bronzejay.strict p h e
  simpa only [A,L,List.length_append,TagCounting.cost,bill,sum6] using r

end Ternary.TagJoint
