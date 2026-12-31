import Ternary.TagCrowdThree

/-! The six-word balance test only needs the full columns. -/
namespace Ternary.TagSix
open Cycle Lift
set_option maxHeartbeats 7670000
set_option maxRecDepth 7676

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

def Inside (L : List (Box d)) (W : Atlas d) :=
  ∀ b∈L, ∃ t, Matches L (word b) (W t)

def Balanced (L : List (Box d)) (W : Atlas d) :=
  ∀ i, Full L i → Twice (fun t => W t i)

theorem core {L : List (Box d)} {W : Atlas d} (p : Inside L W) (h : Balanced L W) :
    CoreCap L := by
  intro i f a
  obtain ⟨u,v,_,m⟩ := pair_only (h i f) a
  refine ⟨W u,W v,?_⟩
  intro c t q
  obtain ⟨s,z⟩ := p c t
  have r := (z i f).symm.trans q
  rcases (m s).mp r with rfl|rfl
  · exact Or.inl z
  exact Or.inr z

theorem surplus {L : List (Box d)} {W : Atlas d} (p : Inside L W) (b : Balanced L W)
    (h : Double L) {s : Selection d} (t : free L s) : 2^d+2^number s≤L.length :=
  TagCrowd.surplus (core p b) h t

theorem strict {L : List (Box d)} {W : Atlas d} (p : Inside L W) (b : Balanced L W)
    (h : Double L) : 2^d<L.length :=
  TagCrowd.strict (core p b) h

end Ternary.TagSix
