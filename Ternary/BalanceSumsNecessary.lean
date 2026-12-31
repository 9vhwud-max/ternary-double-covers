import Ternary.BalanceSumsUnique

/-! Simultaneous balanced and uniquely rare columns at small cost. -/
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
theorem mixture {W : Atlas d} {L : List (Box d)} (p : Inside L W)
    (h : Double L) {s : Selection d} (t : free L s) (n : L.length<2^d+2^number s) :
    ∃ i j, i≠j ∧ Full L i ∧ Full L j ∧ Twice (fun u => W u i) ∧ UniqueRare W j := by
  obtain ⟨i,f,b⟩ := TagReduction.needs_balanced p h t n
  obtain ⟨j,g,a,r,u⟩ := forced p h t n
  have e : i≠j := by intro w; subst j; exact TagReduction.incompatible b r
  exact ⟨i,j,e,f,g,b,a,r,u⟩

theorem necessary {W : Atlas d} {L : List (Box d)} (p : Inside L W)
    (h : Double L) (n : L.length≤2^d) :
    ∃ i j, i≠j ∧ Full L i ∧ Full L j ∧ Twice (fun u => W u i) ∧ UniqueRare W j := by
  let s : Selection d := fun _ => false
  have t : free L s := by intro i e; cases e
  exact mixture p h t (by have := Nat.two_pow_pos (number s); omega)

end Ternary.BalanceSums
