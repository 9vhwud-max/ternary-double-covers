import Ternary.PaleheadCount

/-! Lists of three independent indices. -/
namespace Ternary.Greyshrike
open Cycle Lift
set_option maxHeartbeats 6370000
set_option maxRecDepth 6376

variable {α β γ δ ε : Type} {d t : Nat}

/-- The partition of a fork is indexed independently in the two branches. -/
def grid (A : List α) (L R : List β) : List (α × β × β) :=
  A.flatMap fun a => L.flatMap fun l => R.map (fun r => (a,l,r))

theorem grid_first (a : α) (A : List α) (L R : List β) :
    grid (a::A) L R = grid [a] L R ++ grid A L R := by simp [grid]

theorem grid_second (a : α) (l : β) (L R : List β) :
    grid [a] (l::L) R = grid [a] [l] R ++ grid [a] L R := by simp [grid]

theorem grid_third (a : α) (l r : β) (R : List β) :
    grid [a] [l] (r::R) = (a,l,r) :: grid [a] [l] R := by simp [grid]

theorem grid_length (A : List α) (L R : List β) :
    (grid A L R).length = A.length * (L.length * R.length) := by
  have row (a : α) : (grid [a] L R).length = L.length * R.length := by
    induction L with
    | nil => simp [grid]
    | cons l ls ih =>
      rw [grid_second,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [grid,Nat.add_comm]
  induction A with
  | nil => simp [grid]
  | cons a A ih =>
    rw [grid_first,List.length_append,row,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem grid_mem {a : α} {l r : β} {A : List α} {L R : List β} :
    (a,l,r) ∈ grid A L R ↔ a ∈ A ∧ l ∈ L ∧ r ∈ R := by
  simp [grid]
  grind

theorem grid_map (p : α → γ) (q : β → δ) (g : γ → δ → δ → ε)
    (A : List α) (L R : List β) :
    (grid A L R).map (fun z => g (p z.1) (q z.2.1) (q z.2.2)) =
    (grid (A.map p) (L.map q) (R.map q)).map (fun z => g z.1 z.2.1 z.2.2) := by
  simp [grid, List.map_flatMap, List.flatMap_map,Function.comp_def]

end Ternary.Greyshrike
