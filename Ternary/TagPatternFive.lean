import Ternary.TagSixRare

/-! Preserve the five-word hypothesis only on all-full projections. -/
namespace Ternary.TagPattern
open Cycle Lift
set_option maxHeartbeats 7680000
set_option maxRecDepth 7686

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
open Rainjay (Labels Slot)
open TagCore (restricts)

def AtMostFive (L : List (Box d)) :=
  ∃ W : Labels d, ∀ b∈L, ∃ t, Matches L (word b) (W t)

theorem hereditary {L : List (Box (d+1))} (f : AtMostFive L)
    (i : Fin (d+1)) (x : Hue) : AtMostFive (restrictList L i x) := by
  obtain ⟨W,h⟩ := f
  refine ⟨fun t => TagCore.cut (W t) i,?_⟩
  intro b m
  obtain ⟨c,v,rfl⟩ := source m
  obtain ⟨t,q⟩ := h c v
  exact ⟨t,restricts q i x⟩

theorem stable : Lifts (fun _ L => AtMostFive L) := by
  refine ⟨?_,fun _ _ p i _ x => hereditary p i x⟩
  rintro n L ⟨W,H⟩ c p
  have t : Goldjay.Based W L := by
    intro b h
    obtain ⟨j,v⟩ := H b h
    exact ⟨j,(TagCore.same p v).symm⟩
  obtain ⟨g,q,v⟩ := Goldjay.exact_data W L t (k:=2) c
  rw [←q]
  exact Sunjay.strict W g v

end Ternary.TagPattern
