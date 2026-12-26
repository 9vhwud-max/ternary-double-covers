import Ternary.LapwingRatio

/-! Every deleted axis has the same table count, with no symmetry hypothesis on the boxes. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem omit_sum {α : Type} (A : List α) (f : Word α d → Nat) (i : Fin (d+1)) :
    total (words A (d+1)) (fun T => f (shrink T i)) =
      A.length * total (words A d) f := by
  induction d with
  | zero =>
    rw [show i = 0 by omega,words_step]
    exact (total_const A (total (words A 0) f)).trans (Nat.mul_comm _ _)
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [words_step]
      exact (total_const A (total (words A (d+1)) f)).trans (Nat.mul_comm _ _)
    | succ j =>
      rw [words_step,words_step A f,← total_scale]
      exact congrArg (total A) (funext fun a => ih (fun t => f (a,t)) j)

theorem all_tables (n : Nat) (i : Fin (n+1)) (x : Point n) :
    quota n n * (tables n (n+1)).length ≤ population n n *
        total (tables n (n+1)) (fun T => test (shrink T i) x) := by
  rw [tables_size,tables,omit_sum _ (fun T => test T x),columns_size]
  calc
    _ = population n n * (N n * N n * quota n n) := by
      rw [Nat.pow_succ,population]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (winning n x))

abbrev grid (d : Nat) : List (Point d) := words [0,1,2] d

theorem grid_size (d : Nat) : (grid d).length = 3^d := words_size [0,1,2] d

theorem sumI_const (a d : Nat) : sumI (fun _ : Fin d => a) = d*a := by
  induction d with
  | zero => simp [sumI]
  | succ d ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]

noncomputable def score (T : Data n (n+1)) :=
  sumI (fun i => total (grid n) (fun x => test (shrink T i) x))

theorem score_sum (n : Nat) :
    total (tables n (n+1)) score =
    sumI (fun i : Fin (n+1) => total (grid n) (fun x =>
      total (tables n (n+1)) (fun T => test (shrink T i) x))) := by
  simp only [flip_sum (grid n) (tables n (n+1))]
  rw [sumI_swap]
  rfl

end Ternary.Lapwing
