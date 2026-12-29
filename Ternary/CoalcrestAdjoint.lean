import Ternary.CoalcrestDot

/-! The signed operator is self-adjoint. -/
namespace Ternary.Coalcrest
open Lower Chart
set_option maxHeartbeats 3750000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
theorem adjoint (q : Window d) (f g : Window d → Int) :
    dot (grid d) (run q f) g=dot (grid d) f (run q g) := by
  induction d with
  | zero => simp [dot,grid,run]
  | succ d ih =>
    rw [layers,layers]
    obtain ⟨_|i,p⟩ := q
    · simp only [run,ih]
    simp only [run,distribute,distribute_right,ih]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      simp only [perm,other,show (0 : Fin 3) ≠ 1 by decide,show (1 : Fin 3) ≠ 0 by decide,
        show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
        ne_eq,not_true_eq_false,not_false_eq_true,and_true,and_false,
        ↓reduceIte] <;> omega

theorem orth (q : Window d) : Orthogonal (grid d) (run q) := by
  intro f g e
  have h : run q (run q g)=fun x => width q*g x := funext (twice q g)
  rw [adjoint,h,scalar,e,Int.mul_zero]

end Ternary.Coalcrest
