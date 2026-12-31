import Ternary.PriceSplitSurplus

/-! No six prescribed words can capture a subthreshold cover. -/
namespace Ternary.PriceSplit
open Cycle Lift
set_option maxHeartbeats 8760000
set_option maxRecDepth 8766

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
theorem escape {L : List (Box d)} (h : Double L) {s : Selection d} (t : free L s)
    (n : L.length<2^d+2^number s) (W : Atlas d) :
    ∃ b∈L, ∀ k, ¬ Matches L (word b) (W k) := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_le_of_gt n
  apply surplus (W:=W) _ h t
  intro b m
  apply Classical.byContradiction
  intro u
  exact z ⟨b,m,fun k a => u ⟨k,a⟩⟩

end Ternary.PriceSplit
