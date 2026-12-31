import Ternary.ForkBoardTally

/-! A complete partition and its cartesian product. -/
namespace Ternary.ForkBoard
open Cycle Lift
set_option maxHeartbeats 9210000
set_option maxRecDepth 9216

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
structure Floor where
  d : Nat
  Key : Type
  keys : List Key
  box : Key → Box d
  all : ∀ a, a∈keys
  len : keys.length=2^d
  tile : ∀ x, tally (keys.map box) x=1

theorem distinct (P : Floor) : P.keys.Nodup :=
  Stripehead.separate P.box P.keys fun x => Nat.le_of_eq (P.tile x)

def tensor (P Q : Floor) : Floor where
  d := Q.d+P.d
  Key := P.Key × Q.Key
  keys := rect P.keys Q.keys
  box := fun z => glue (P.box z.1) (Q.box z.2)
  all := fun z => ForkCells.places (P.all z.1) (Q.all z.2)
  len := by rw [ForkCells.length,P.len,Q.len,Nat.pow_add,Nat.mul_comm]
  tile := by
    intro x
    rw [chart,amount,P.tile,Q.tile]

def unit : Floor where
  d := 0
  Key := Unit
  keys := [()]
  box := fun _ => ()
  all := by intro a; cases a; simp
  len := rfl
  tile := by intro x; rfl

end Ternary.ForkBoard
