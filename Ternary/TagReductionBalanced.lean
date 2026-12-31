import Ternary.TagPackingBonus

/-! A violation forces a fully balanced column. -/
namespace Ternary.TagReduction
open Cycle Lift
set_option maxHeartbeats 7970000
set_option maxRecDepth 7976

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
theorem incompatible {W : Atlas d} {i : Fin d} (b : Twice (fun t => W t i))
    {a : Hue} (r : Rare W i a) : False := by
  obtain ⟨u,v,n,x,y⟩ := b a
  exact n (r u v x y)

theorem needs_balanced {W : Atlas d} {L : List (Box d)} (p : Inside L W)
    (h : Double L) {s : Selection d} (t : free L s) (n : L.length<2^d+2^number s) :
    ∃ i, Full L i ∧ Twice (fun u => W u i) := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_le_of_gt n
  apply TagPacking.surplus p _ h t
  intro i f
  apply Classical.byContradiction
  intro m
  refine z ⟨i,f,?_⟩
  intro a
  apply Classical.byContradiction
  intro e
  refine m ⟨a,?_⟩
  intro u v x y
  exact Classical.byContradiction fun k => e ⟨u,v,k,x,y⟩

end Ternary.TagReduction
