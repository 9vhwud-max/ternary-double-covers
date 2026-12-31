import Ternary.TagLiftInduction

/-! An exponential bonus from coordinates that are not full. -/
namespace Ternary.TagCrowd
open Cycle Lift
set_option maxHeartbeats 7660000
set_option maxRecDepth 7666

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

def number : {n : Nat} → Selection n → Nat
  | 0,_ => 0
  | _+1,s => number (Marshjay.cut s)+(if s 0 then 1 else 0)

theorem binary (s : Selection d) : bonus s=2^number s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bonus,number,ih]
    cases e : s 0 <;> simp [Nat.pow_succ,Nat.mul_comm]

theorem stable : Lifts (fun _ L => CoreCap L) :=
  ⟨fun _ _ p c h => TagCore.endpoint p h c,fun _ _ p i _ x => TagCore.descend p i x⟩

theorem surplus {L : List (Box d)} (p : CoreCap L) (h : Double L)
    {s : Selection d} (t : free L s) : 2^d+2^number s≤L.length := by
  rw [←binary]
  exact promote stable p h s t

theorem strict {L : List (Box d)} (p : CoreCap L) (h : Double L) :
    2^d<L.length := by
  let s : Selection d := fun _ => false
  have t : free L s := by intro _ e; cases e
  have z := promote stable p h s t
  rw [TagLift.none_set s (fun _ => Bool.false_ne_true)] at z
  exact z

end Ternary.TagCrowd
