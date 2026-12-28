import Ternary.ShoebillInsert

/-! Keep track of price, pair columns, and remaining variation after choosing the first star. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

structure Rate (d : Nat) where
  m : Nat
  r : Fin d → Nat
  l : Fin d → Nat
  bounded : ∀ i, l i≤r i
  small : ∀ i, r i≤1

namespace Rate
def singles (b : Rate d) := sumI (fun i => 1-b.r i)
def changes (b : Rate d) := sumI b.l
def measure (b : Rate d) (k : Nat) := mixCount k b.m b.singles b.changes
def sample {k : Nat} (b : Rate (d+k)) (R : Order (d+k)) :=
  deal b.m (front d k (fun i => b.r (R.read i))) (front d k (fun i => b.l (R.read i)))

def residual (b : Rate (d+1)) (i : Fin (d+1)) : Rate d where
  m := if b.r i=0 then b.m else b.l i
  r := fun j => b.r (insert i j)
  l := fun j => if b.r i=0 then b.l (insert i j) else 0
  bounded := fun j => by split;exact b.bounded _;exact Nat.zero_le _
  small := fun j => b.small _

theorem split_singles (b : Rate (d+1)) (i : Fin (d+1)) :
    1-b.r i+(b.residual i).singles=b.singles :=
  perm_tail i (fun j => 1-b.r j)

theorem split_changes (b : Rate (d+1)) (i : Fin (d+1)) :
    (b.residual i).changes=if b.r i=0 then b.changes else 0 := by
  have e := perm_tail i b.l
  have t := b.bounded i
  by_cases h : b.r i=0
  · simp only [changes,residual,ite_eq_left h];omega
  simp only [changes,residual,ite_eq_right h,sumI_zero]

end Rate

end Ternary.Shoebill
