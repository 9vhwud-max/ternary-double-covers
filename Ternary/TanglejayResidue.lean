import Ternary.TanglejayUniform

/-! Reading the reflection error as a signed sum. -/
namespace Ternary.Tanglejay
open Cycle Lift
set_option maxHeartbeats 7420000
set_option maxRecDepth 7426

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)

def prices (L : List (Box d)) (u : Bool) (r : Flags d) :=
  (L.map (fun b => cost (layout b u) r)).sum

def baseCost (n : Nat) : Board n := cost (fun _ => rate)

def residue (L : List (Box d)) (k : Nat) : Board d :=
  fun r => prices L true r+prices L false r-2*(k : Int)*baseCost d r

theorem box_eval (u : Bool) (r : Chart d) (b : Box d) :
    cost (layout b u) (coord r)=(value (choose u) (uniform d) r b : Int) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [value,Int.natCast_mul]
    exact congrArg (fun t => bill u r.1 b.1*t) (ih r.2 b.2)

theorem list_eval (u : Bool) (r : Chart d) (L : List (Box d)) :
    prices L u (coord r)=(charge L (choose u) (uniform d) r : Int) := by
  unfold prices charge
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.natCast_add,ih,box_eval]

theorem rate_eval (r : Chart d) :
    baseCost d (coord r)=(level (uniform d) r : Int) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [level,Int.natCast_mul]
    exact congrArg (fun t => rate r.1*t) (ih r.2)

theorem exact_iff (L : List (Box d)) (k : Nat) (r : Chart d) :
    residue L k (coord r)=0 ↔
      charge L Query.hi (uniform d) r+charge L Query.lo (uniform d) r=
        2*k*level (uniform d) r := by
  rw [residue,list_eval,list_eval,rate_eval,Int.sub_eq_zero,←Int.natCast_add,
    show 2*(k : Int)*level (uniform d) r=((2*k*level (uniform d) r : Nat) : Int) by
      simp only [Int.natCast_mul]; rfl,Int.ofNat_inj]
  rfl

end Ternary.Tanglejay
