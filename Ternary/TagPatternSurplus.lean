import Ternary.TagPatternFive

/-! Quantitative surplus for at most five projected words. -/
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

theorem surplus {L : List (Box d)} (p : AtMostFive L) (h : Double L)
    {s : Selection d} (t : free L s) : 2^d+2^number s≤L.length := by
  rw [←TagCrowd.binary]
  exact promote stable p h s t

theorem strict {L : List (Box d)} (p : AtMostFive L) (h : Double L) :
    2^d<L.length := by
  let s : Selection d := fun _ => false
  have t : free L s := by intro _ e;cases e
  have z := promote stable p h s t
  rw [TagLift.none_set s (fun _ => Bool.false_ne_true)] at z
  exact z

theorem escapes {L : List (Box d)} (h : Double L) (n : L.length≤2^d)
    (W : Labels d) :
    ∃ c∈L, ∀ t : Slot, ∃ i, Full L i ∧ word c i≠W t i := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_lt_of_ge n
  apply strict _ h
  refine ⟨W,?_⟩
  intro b m
  apply Classical.byContradiction
  intro p
  refine z ⟨b,m,?_⟩
  intro t
  apply Classical.byContradiction
  intro q
  exact p ⟨t,fun i g => Classical.byContradiction fun r => q ⟨i,g,r⟩⟩

end Ternary.TagPattern
