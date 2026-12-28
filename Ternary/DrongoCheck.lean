import Ternary.CurassowSparse

/-! A verified finite checker deleting one coordinate at a time. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

/-- Check physical multiplicities by restricting the lists before each branch. -/
def check : {d : Nat} → List (Box d) → List (Box d) → Bool
  | 0, C, B => decide (C.length+2*B.length=2)
  | _+1, C, B =>
    check (crop (some 0) C) (crop (some 0) B) &&
    check (crop (some 1) C) (crop (some 1) B) &&
    check (crop (some 2) C) (crop (some 2) B)

theorem zero (A : List (Box 0)) : tally A ()=A.length := by
  change total A (fun _ => 1)=_;rw [total_const,Nat.one_mul]

theorem checked (e : check A M=true) : Mixed A M := by
  induction d with
  | zero =>
    intro x;cases x
    simp only [check,decide_eq_true_eq] at e
    rw [zero,zero]
    exact e
  | succ d ih =>
    rw [check] at e
    simp only [Bool.and_eq_true] at e
    rintro ⟨a,x⟩
    rw [←project_tally,←project_tally]
    rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl
    · exact ih e.1.1 x
    · exact ih e.1.2 x
    exact ih e.2 x

def hasDoubles : {d : Nat} → List (Box d) → Bool
  | 0, C => decide (C.length=0 ∨ C.length=2)
  | _+1, C => hasDoubles (crop (some 0) C) &&
    hasDoubles (crop (some 1) C) && hasDoubles (crop (some 2) C)

theorem verified (e : hasDoubles A=true) : Twice A := by
  induction d with
  | zero =>
    intro x;cases x
    simp only [hasDoubles,decide_eq_true_eq] at e
    rw [zero];exact e
  | succ d ih =>
    rw [hasDoubles] at e
    simp only [Bool.and_eq_true] at e
    rintro ⟨a,x⟩
    rw [←project_tally]
    rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl
    · exact ih e.1.1 x
    · exact ih e.1.2 x
    exact ih e.2 x

end Ternary.Drongo
