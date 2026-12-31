import Ternary.BalanceTripleCore

/-! The exponential bonus for mixed four-one-one and two-two-two columns. -/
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
theorem surplus {L : List (Box d)} {W : Atlas d} (p : Inside L W)
    (b : Regular L W) (h : Double L) {s : Selection d} (t : free L s) :
    2^d+2^number s≤L.length := by
  rw [←TagCrowd.binary]
  exact promote stable ⟨W,p,b⟩ h s t

theorem strict {L : List (Box d)} {W : Atlas d} (p : Inside L W)
    (b : Regular L W) (h : Double L) : 2^d<L.length := by
  let s : Selection d := fun _ => false
  have z := promote stable ⟨W,p,b⟩ h s (by intro i e; cases e)
  rw [TagLift.none_set s (fun _ => Bool.false_ne_true)] at z
  exact z

end Ternary.BalanceTriple
