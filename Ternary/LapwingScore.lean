import Ternary.LapwingErase

/-! Choose one table for all axes and then one light label class, retaining true triangles. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem many (n : Nat) :
    ∃ T : Data n (n+1), quota n n * ((n+1)*3^n) ≤ population n n * score T := by
  apply choose_high (tables n (n+1))
  · rw [tables_size]
    exact pop_pos n (n+1)
  · rw [score_sum,← sumI_mul]
    have e : sumI (fun _ : Fin (n+1) =>
        total (grid n) (fun _ => quota n n * (tables n (n+1)).length)) =
        quota n n * ((n+1)*3^n) * (tables n (n+1)).length := by
      rw [sumI_const,total_const,grid_size]
      ac_rfl
    rw [← e]
    apply sumI_mono
    intro i
    rw [← total_scale]
    exact total_le _ _ _ (fun x _ => all_tables n i x)

def tri (A : List (Box (d+1))) (i : Fin (d+1)) (x : Point d) : Nat :=
  if carriers A i x 0 = 1 ∧ carriers A i x 1 = 1 ∧ carriers A i x 2 = 1 then 1 else 0

def lines (A : List (Box (d+1))) :=
  sumI (fun i => total (grid d) (fun x => tri A i x))

theorem paid (T : Data n (n+1)) (b : G n) : score T ≤ lines (book T b) := by
  apply sumI_mono
  intro i
  apply total_le
  intro x _
  unfold test ok
  split
  next h =>
    have e := triangle T b i x h
    simp [tri,e]
  next => exact Nat.zero_le _

theorem lines_nil (d : Nat) : lines (d := d) [] = 0 := by
  have e (i : Fin (d+1)) (x : Point d) : tri [] i x = 0 := by
    simp [tri,carriers,KiteCore.bucket,tally]
  simp [lines,e,total_const,sumI_zero]

theorem obtain_grid (n : Nat) : ∃ A : List (Box (n+1)),
    (∀ z ∈ A, Wall.AllPair z) ∧ (∀ x, tally A x % 2 = 0) ∧
    0 < A.length ∧ 2^n * A.length ≤ 3^(n+1) ∧
    quota n n * ((n+1)*3^n) ≤ population n n * lines A := by
  obtain ⟨T,h⟩ := many n
  obtain ⟨b,e⟩ := small_book T
  have g := Nat.le_trans h (Nat.mul_le_mul_left _ (paid T b))
  refine ⟨book T b,all_pair _ _,even_hits _ _,?_,e,g⟩
  cases q : book T b with
  | nil =>
    rw [q,lines_nil,Nat.mul_zero] at g
    have : 0 < quota n n * ((n+1)*3^n) :=
      Nat.mul_pos (quota_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
    omega
  | cons => simp

end Ternary.Lapwing
