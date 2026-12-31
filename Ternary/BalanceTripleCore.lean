import Ternary.BalanceMixedAffine

/-! Two rare letters or balance on each full column is preserved by slicing. -/
namespace Ternary.BalanceTriple
open Cycle Lift
set_option maxHeartbeats 8260000
set_option maxRecDepth 8266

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
open BalanceMixed (Duo)
def Regular (L : List (Box d)) (W : Atlas d) :=
  ∀ i, Full L i → Twice (fun s => W s i) ∨ Duo W i

def Eligible (L : List (Box d)) :=
  ∃ W, Inside L W ∧ Regular L W

theorem hereditary {L : List (Box (d+1))} (p : Eligible L)
    (i : Fin (d+1)) (x : Hue) : Eligible (restrictList L i x) := by
  obtain ⟨W,u,v⟩ := p
  refine ⟨fun t => TagCore.cut (W t) i,?_,?_⟩
  · intro b m
    obtain ⟨c,q,rfl⟩ := source m
    obtain ⟨j,w⟩ := u c q
    exact ⟨j,TagCore.restricts w i x⟩
  intro j f
  exact v _ (Suncrest.lift f)

theorem stable : Lifts (fun _ L => Eligible L) := by
  refine ⟨?_,fun _ _ p i _ x => hereditary p i x⟩
  rintro n L ⟨W,u,v⟩ h p
  have m : TagProjection.Full W := by
    intro i a
    obtain ⟨b,r,s⟩ := p i a
    obtain ⟨t,z⟩ := u b r
    exact ⟨t,(z i (p i)).symm.trans s⟩
  have e : Bronzejay.Uses L W := by
    intro b r
    obtain ⟨t,z⟩ := u b r
    exact ⟨t,TagCore.same p z⟩
  obtain ⟨g,b,a⟩ := TagBlock.build L W e
  rw [←b]
  exact BalanceMixed.strict (fun y => (a y).trans (h _)) m (fun i => v i (p i))

end Ternary.BalanceTriple
