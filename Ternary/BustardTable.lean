import Ternary.BustardMeet

/-! A table of projected occurrences over a fixed actual point. -/
namespace Ternary.Bustard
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
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

/-- First two positions are the table. The third is the trigger. -/
def Panel3 (C : List (Box (d+3))) :=
  DoubleSide C ∧ DoubleSide (Row C) ∧ DoubleSide (Row (Row C))

def Face (C : List (Box (d+3))) (a b : Fin 3) :=
  crop (some b) (crop (some a) C)

def avoids (C : List (Box (d+3))) (a b : Fin 3) :=
  ∀ u∈C, u.1=.omitOne a ∨ u.2.1=.omitOne b

def entry (u : Box (d+3)) (x : Point d) (a b : Fin 3) :=
  u.1.hit a*(u.2.1.hit b*hit u.2.2.2 x)

def cell (C : List (Box (d+3))) (x : Point d) (a b : Fin 3) :=
  total C (fun u => entry u x a b)

theorem show_hit : ∀ (s : Side) (v : Fin 3), shows (some v) s=s.hit v := by
  intro s;cases s <;> rename_i w <;> revert w <;> decide

theorem crop_cost (L : List (Box (d+1))) (a : Fin 3) (f : Box d → Nat) :
    total (crop (some a) L) f=total L (fun u => u.1.hit a*f u.2) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    have e : ∀ (s : Side) (v : Fin 3), s.hit v=0 ∨ s.hit v=1 := by
      intro s;cases s <;> rename_i w <;> revert w <;> decide
    rcases e u.1 a with h|h <;> simp [crop,show_hit,h,total_cons,ih]

theorem face_cell (C : List (Box (d+3))) (x a b) :
    tally (Row (Face C a b)) x=cell C x a b := by
  unfold Face
  rw [show ∀ D : List (Box (d+1)), tally (Row D) x=total D (fun u => hit u.2 x) by
    intro D;simp [Row,tally,total,Function.comp_def]]
  rw [crop_cost,crop_cost];rfl

theorem face_pair (p : Panel3 C) (a b) : DoubleSide (Face C a b) :=
  fun c m => p.2.2 c (tail_subset _ (crop_row _ _ m))

theorem face_twice (t : Twice C) (a b) : Twice (Face C a b) :=
  project_twice (project_twice t a) b

end Ternary.Bustard
