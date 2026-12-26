import Ternary.RazorbillFactor

/-! The diagonal gives exactly one antipodal mark. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

variable (D : Base α) (T : α → α → Bool) (x : Tile α) (i : α)

theorem left_low : Low 1 (fun w : Pairing α => flow D T w.1 i) := by
  unfold flow
  exact parity_low D.axes (fun j w => T j i && w.1 j)
    (fun j => (const_low (n := 0) (T j i)).mul (bit_low (false,j)))

theorem right_low : Low 1 (fun w : Pairing α => flow D T w.2 i) := by
  unfold flow
  exact parity_low D.axes (fun j w => T j i && w.2 j)
    (fun j => (const_low (n := 0) (T j i)).mul (bit_low (true,j)))

theorem head_low : Low 2 (head D T x i) :=
  quad_low (x i) (bit_low (false,i)) (bit_low (true,i))
    (left_low D T i) (right_low D T i)

theorem lo_low : Low 1 (lo D T x i) :=
  rest_low (x i) (bit_low (false,i)) (bit_low (true,i))
    (left_low D T i) (right_low D T i)

theorem row_low : Low 2 (row D T x i) := by
  have e : row D T x i = fun w => Bool.xor (head D T x i w) (lo D T x i w) :=
    funext (fun _ => expand _ _ _ _ _)
  rw [e]
  exact .add (head_low D T x i) ((lo_low D T x i).raise (by decide))

theorem diff_low : Low 1 (fun w => Bool.xor (row D T x i w) (head D T x i w)) := by
  have e : (fun w => Bool.xor (row D T x i w) (head D T x i w)) = lo D T x i := by
    funext w
    have u (a b : Bool) : Bool.xor (Bool.xor a b) a = b := by revert a b; decide
    simp only [row,expand,head,lo,u]
  rw [e]
  exact lo_low D T x i

theorem diag_word (z : Mask α) :
    every D.axes (fun j => head D T x j (z,z)) =
      (decide (Meets (endpt true) x) && decide (z = fun _ => true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [every_iff,head,coincident,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro f
    exact ⟨fun j => (f j (D.full j)).2,funext (fun j => (f j (D.full j)).1)⟩
  · rintro ⟨q,rfl⟩ j _
    exact ⟨rfl,q j⟩

/-- The whole $2d$-variable sum is just the contribution of the positive antipode. -/
theorem one_term :
    D.sigma (fun w => every D.axes (fun j => row D T x j w)) =
    decide (Meets (endpt true) x) := by
  rw [D.leading (row D T x) (head D T x) (row_low D T x)
    (head_low D T x) (diff_low D T x)]
  have g (u v : Mask α) :
      every D.axes (fun j => head D T x j (u,v)) =
      every D.axes (fun j => head D T x j (v,u)) :=
    every_congr _ (fun _ _ => swap _ _ _ _ _)
  unfold Base.sigma
  rw [diagonal _ _ g]
  simp only [diag_word,parity_and]
  have t := parity_single D.simple (D.complete (fun _ => true))
    (fun z => decide (z = fun _ => true)) (by simp)
  rw [t]; simp

end Ternary.Razorbill
