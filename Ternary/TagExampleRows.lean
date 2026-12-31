import Ternary.TagTrialSides

/-! An explicit thirty-six occurrence realization of a balanced six-slot profile. -/
namespace Ternary.TagExample
open Cycle Lift
set_option maxHeartbeats 7710000
set_option maxRecDepth 7716

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}
open TagComparison (SquarePlus)
open Pinejay (Connected)
open Dawnfinch (dot sign)
open TagTrial (Both)

def row : Nat → Point 4
  | 0 => (2,2,2,0,())
  | 1 => (2,2,2,1,())
  | 2 => (0,0,0,0,())
  | 3 => (0,1,1,1,())
  | 4 => (1,0,1,2,())
  | _ => (1,1,0,2,())

def W : Atlas 4 := fun t i => coord (row t.val) i

def masks (t : Six) : List Nat :=
  match t.val with
  | 0 => [0,1,2,3,6,7,8,9]
  | 1 => [0,1,2,3,8,9,10,11,12,13,14,15]
  | _ => [4,5,10,11]

def bit (m k : Nat) (x : Hue) : Side :=
  if m/k%2=0 then .one x else .omitOne x

def pack (t : Six) (m : Nat) : Box 4 :=
  (bit m 8 (W t 0),bit m 4 (W t 1),bit m 2 (W t 2),bit m 1 (W t 3),())

def boxes : List (Box 4) :=
  (List.finRange 6).flatMap fun t => (masks t).map (pack t)

theorem belongs (t : Six) {m : Nat} (h : m∈masks t) : pack t m∈boxes :=
  List.mem_flatMap.mpr ⟨t,List.mem_finRange t,List.mem_map.mpr ⟨m,h,rfl⟩⟩

theorem size : boxes.length=36 := by decide +kernel

theorem tags (t : Six) (m : Nat) : word (pack t m)=W t := by
  have w (k : Nat) (x : Hue) : tag (bit m k x)=x := by
    unfold bit
    split <;> rfl
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 from by revert i; decide) with rfl|rfl|rfl|rfl
  · exact w _ _
  · exact w _ _
  · exact w _ _
  · exact w _ _

theorem inside : Bronzejay.Uses boxes W := by
  intro c h
  obtain ⟨t,_,p⟩ := List.mem_flatMap.mp h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp p
  exact ⟨_,tags t m⟩

theorem balanced : Bronzejay.Balanced W := by
  unfold Bronzejay.Balanced Bronzejay.Twice
  decide +kernel

end Ternary.TagExample
