import Ternary.PriceMassStrict

/-! The six-word condition persists on every slice. -/
namespace Ternary.PriceMass
open Cycle Lift
set_option maxHeartbeats 8750000
set_option maxRecDepth 8756

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)
open TagCore (Matches CoreCap)
open TagLift (Selection free bonus Lifts promote)
open Bronzejay (Atlas Six Twice pair_only)
open TagCrowd (number)
open TagSix (Inside Rare)

def Eligible (L : List (Box d)) :=
  ∃ W, Inside L W

theorem hereditary {L : List (Box (d+1))} (p : Eligible L)
    (i : Fin (d+1)) (x : Hue) : Eligible (restrictList L i x) := by
  obtain ⟨W,u⟩ := p
  refine ⟨fun t => TagCore.cut (W t) i,?_⟩
  intro b m
  obtain ⟨c,q,rfl⟩ := source m
  obtain ⟨j,w⟩ := u c q
  exact ⟨j,TagCore.restricts w i x⟩

theorem stable : Lifts (fun _ L => Eligible L) := by
  refine ⟨?_,fun _ _ p i _ x => hereditary p i x⟩
  rintro n L ⟨W,u⟩ h a
  exact exact_core u h a

end Ternary.PriceMass
