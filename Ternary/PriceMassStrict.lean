import Ternary.PriceEvenCost

/-! The full-column six-slot bound without a profile assumption. -/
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

theorem strict {W : Atlas d} {g : TagProjection.Tables d} (f : TagProjection.Full W)
    (h : TagProjection.Exact W g) : 2^d<TagProjection.bill g := by
  obtain ⟨E,e,v,u⟩ := PriceShape.choose W
  exact Nat.lt_of_not_le fun n => PriceEven.impossible f h n v u

theorem exact_core {L : List (Box d)} {W : Atlas d} (p : Inside L W)
    (h : Double L) (a : ∀ i, Full L i) : 2^d<L.length := by
  have m : TagProjection.Full W := by
    intro i v
    obtain ⟨b,r,s⟩ := a i v
    obtain ⟨t,z⟩ := p b r
    exact ⟨t,(z i (a i)).symm.trans s⟩
  have e : Bronzejay.Uses L W := by
    intro b r
    obtain ⟨t,z⟩ := p b r
    exact ⟨t,TagCore.same a z⟩
  obtain ⟨g,b,c⟩ := TagBlock.build L W e
  rw [←b]
  exact strict m (fun y => (c y).trans (h _))

end Ternary.PriceMass
