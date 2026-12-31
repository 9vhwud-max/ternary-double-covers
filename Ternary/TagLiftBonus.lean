import Ternary.TagCoreHereditary

/-! A product of two for each designated non-full coordinate. -/
namespace Ternary.TagLift
open Cycle Lift
set_option maxHeartbeats 7650000
set_option maxRecDepth 7656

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

abbrev Selection (n : Nat) := Fin n → Bool

def free (L : List (Box d)) (s : Selection d) :=
  ∀ i, s i=true → ¬Full L i

def bonus : {n : Nat} → Selection n → Nat
  | 0,_ => 1
  | _+1,s => (if s 0 then 2 else 1)*bonus (Marshjay.cut s)

def pull (s : Selection (d+1)) (i : Fin (d+1)) : Selection d :=
  fun j => s (old i j)

theorem remains {L : List (Box (d+1))} {s : Selection (d+1)} (f : free L s)
    (i : Fin (d+1)) (x : Hue) : free (restrictList L i x) (pull s i) :=
  fun j p t => f (old i j) p (Suncrest.lift t)

theorem divide (s : Selection (d+1)) (i : Fin (d+1)) :
    bonus s=(if s i then 2 else 1)*bonus (pull s i) := by
  induction d with
  | zero =>
    rw [show i=0 from Fin.ext (by omega)]
    rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [bonus,ih (Marshjay.cut s) i]
      rw [Nat.mul_left_comm]
      rfl

theorem none_set (s : Selection d) (e : ∀ i, s i≠true) : bonus s=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bonus,ite_eq_right (e 0),ih (Marshjay.cut s) (fun i => e i.succ),Nat.one_mul]

end Ternary.TagLift
