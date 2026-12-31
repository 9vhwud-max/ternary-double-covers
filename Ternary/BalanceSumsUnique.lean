import Ternary.BalanceTripleSurplus

/-! Exactly one rare letter in a forced full column. -/
namespace Ternary.BalanceSums
open Cycle Lift
set_option maxHeartbeats 8270000
set_option maxRecDepth 8276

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
def UniqueRare (W : Atlas d) (j : Fin d) :=
  ∃ a, Rare W j a ∧ ∀ b, Rare W j b → b=a

theorem classify {W : Atlas d} {j : Fin d}
    (t : ¬ Twice (fun u => W u j)) (u : ¬ Duo W j) : UniqueRare W j := by
  have e : ∃ a, Rare W j a := by
    apply Classical.byContradiction
    intro f
    apply t
    intro a
    apply Classical.byContradiction
    intro g
    refine f ⟨a,?_⟩
    intro x y p q
    exact Classical.byContradiction fun z => g ⟨x,y,z,p,q⟩
  obtain ⟨a,p⟩ := e
  exact ⟨a,p,fun b q => Classical.byContradiction fun r => u ⟨b,a,r,q,p⟩⟩

theorem forced {W : Atlas d} {L : List (Box d)} (p : Inside L W)
    (h : Double L) {s : Selection d} (t : free L s) (n : L.length<2^d+2^number s) :
    ∃ j, Full L j ∧ UniqueRare W j := by
  apply Classical.byContradiction
  intro u
  apply Nat.not_le_of_gt n
  apply BalanceTriple.surplus p _ h t
  intro j f
  apply Classical.byContradiction
  intro w
  exact u ⟨j,f,classify (fun a => w (.inl a)) (fun b => w (.inr b))⟩

end Ternary.BalanceSums
