import Ternary.ShoebillBinomial

/-! Choose the top coordinate, retaining a free order on the remaining positions. -/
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

def insert (i : Fin (d+1)) (j : Fin d) := exchange 0 i j.succ

def extend (u : Fin d → Fin d) : Fin (d+1) → Fin (d+1) :=
  Fin.cases 0 (fun j => (u j).succ)

theorem extend_inv (u v : Fin d → Fin d) (h : ∀ i, u (v i)=i) (x : Fin (d+1)) :
    extend u (extend v x)=x := by
  cases x using Fin.cases with
  | zero => rfl
  | succ i => change (u (v i)).succ=i.succ;rw [h]

def push (i : Fin (d+1)) (R : Order d) : Order (d+1) where
  read := fun j => exchange 0 i (extend R.read j)
  back := fun j => extend R.back (exchange 0 i j)
  left := fun j => by rw [extend_inv _ _ R.left,undo]
  right := fun j => by rw [undo,extend_inv _ _ R.right]

theorem push_first (i : Fin (d+1)) (R : Order d) : (push i R).read 0=i := by
  change Nighthawk.exchange 0 i 0=i
  simp [Nighthawk.exchange]

theorem push_next (i : Fin (d+1)) (R : Order d) (j : Fin d) :
    (push i R).read j.succ=insert i (R.read j) := rfl

theorem exchange_sum (i j : Fin d) (f : Fin d → Nat) :
    sumI (fun k => f (exchange i j k))=sumI f := by
  let u := fun a b : Fin d => if b=a then 1 else 0
  have g (x : Fin d) : f (exchange i j x)+f i*u i x+f j*u j x=
      f x+f i*u j x+f j*u i x := by
    by_cases p : x=i <;> by_cases q : x=j
    · subst x;subst j;simp [u,Nighthawk.exchange]
    · subst x;simp [u,Nighthawk.exchange,q] <;> omega
    · subst x;simp [u,Nighthawk.exchange,p] <;> omega
    simp [u,Nighthawk.exchange,p,q]
  have a := congrArg sumI (funext g)
  have b (y : Fin d) : sumI (u y)=1 := sumI_delta _
  simp only [sumI_add,sumI_mul,b] at a
  omega

theorem perm_tail (i : Fin (d+1)) (f : Fin (d+1) → Nat) :
    f i+sumI (fun j => f (insert i j))=sumI f := by
  have g := exchange_sum 0 i f
  rw [sumI,show exchange 0 i 0=i from ite_eq_left rfl] at g
  exact g

end Ternary.Shoebill
