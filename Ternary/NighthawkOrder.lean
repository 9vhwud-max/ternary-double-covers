import Ternary.NighthawkNeed

/-! Coordinate permutations on words and the two sides of a hit. -/
namespace Ternary.Nighthawk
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
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

/-- Permutations represented by a read map and its inverse. -/
structure Order (d : Nat) where
  read : Fin d → Fin d
  back : Fin d → Fin d
  left : ∀ a, read (back a)=a
  right : ∀ a, back (read a)=a

def fromTable : {d : Nat} → (Fin d → α) → Word α d
  | 0,_ => ()
  | _+1,u => (u 0,fromTable (fun i => u i.succ))

theorem returns (u : Fin d → α) (i) : axis (fromTable u) i=u i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => u j.succ) i

def reorder (F : Fin d → Fin d) (b : Word α d) :=
  fromTable (fun j => axis b (F j))

theorem read_at (F : Fin d → Fin d) (b : Word α d) (i) :
    axis (reorder F b) i=axis b (F i) := returns _ _

theorem all_entries (b : Box d) (x : Point d) :
    hit b x=1 ↔ ∀ i, (axis b i).hit (axis x i)=1 := by
  induction d with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ d ih =>
    change b.1.hit x.1*hit b.2 x.2=1 ↔ _
    constructor
    · intro h i;cases i using Fin.cases with
      | zero => exact Nat.eq_one_of_mul_eq_one_right h
      | succ i => exact (ih b.2 x.2).mp (Nat.eq_one_of_mul_eq_one_left h) i
    intro h
    rw [show b.1.hit x.1=1 from h 0,(ih b.2 x.2).mpr (fun i => h i.succ)]

theorem perm_hit_one (R : Order d) (b : Box d) (x : Point d) :
    hit (reorder R.read b) x=hit b (reorder R.back x) := by
  have u : hit (reorder R.read b) x=1 ↔ hit b (reorder R.back x)=1 := by
    rw [all_entries,all_entries]
    constructor
    · intro h i
      have y := h (R.back i)
      rw [read_at,R.left] at y
      rw [read_at];exact y
    intro h i
    have y := h (R.read i)
    rw [read_at,R.right] at y
    rw [read_at];exact y
  have := hitBit (reorder R.read b) x
  have := hitBit b (reorder R.back x)
  omega

end Ternary.Nighthawk
