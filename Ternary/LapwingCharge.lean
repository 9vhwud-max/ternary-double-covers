import Ternary.LapwingProject

/-! Averaged collision charge for a fresh column, uniform in the ternary letter. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

abbrev columns (n : Nat) : List (Col n) := cross (group n) (group n)
abbrev tables (n d : Nat) : List (Data n d) := words (columns n) d
abbrev N (n : Nat) := 2^n

theorem columns_size (n : Nat) : (columns n).length = N n * N n := by
  rw [columns,cross_size,group_size]

theorem tables_size (n d : Nat) : (tables n d).length = (N n * N n)^d := by
  rw [tables,words_size,columns_size]

theorem first_sum (q : G n → Nat) (a : G n) :
    total (group n) (fun x => q (op a x)) = total (group n) q := by
  simp only [sym a]
  exact shift_sum q a

theorem charge (q : G n → Nat) (a : G n) (v : Fin 3) :
    total (columns n) (fun c => q (op (op a (lhs c v)) (rhs c v))) =
      N n * total (group n) q := by
  rw [columns,cross_sum]
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl|rfl|rfl
  · simp [lhs,rhs,nil_right,first_sum,total_const,group_size,N,Nat.mul_comm]
  · simp only [lhs,rhs]
    simp [nil_right,total_const,group_size]
    rw [show (fun x => q (op a x) * 2^n) = (fun x => 2^n * q (op a x)) from
        funext (fun _ => Nat.mul_comm _ _),total_scale,first_sum]
  · simp [lhs,rhs,first_sum,total_const,group_size,N,Nat.mul_comm]

noncomputable def ok (q : G n → Nat) : Nat := if Thin q then 1 else 0

noncomputable def test (T : Data n d) (x : Point d) := ok (counts T x)

theorem survive (T : Data n d) (x : Point d) (v : Fin 3) :
    (N n - 2^d) * N n * test T x ≤
      total (columns n) (fun c => test (d := d+1) (c,T) (v,x)) := by
  by_cases h : Thin (counts T x)
  · obtain ⟨a,m⟩ := attained T x
    have z := properties T x
    have k : total (columns n) (fun _ => 1) ≤ total (columns n)
        (fun c => test (d := d+1) (c,T) (v,x) + counts T x (op (op a (lhs c v)) (rhs c v))) := by
      apply total_le
      intro c _
      by_cases u : counts T x (op (op a (lhs c v)) (rhs c v)) = 0
      · have b := separate _ z.1 _ _ _ h m u
        unfold test
        erw [count_step (d := d) (c,T) (v,x)]
        simp [ok,b]
      · omega
    rw [total_const,columns_size,total_plus,charge,z.2.1] at k
    rw [show test T x = 1 by simp [test,ok,h],Nat.mul_one,Nat.sub_mul,Nat.mul_comm (2^d)]
    omega
  · simp [test,ok,h]

end Ternary.Lapwing
