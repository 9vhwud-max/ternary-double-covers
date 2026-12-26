import Ternary.LapwingBook

/-! Parity on every ternary point, and counting the partition in two ways. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem properties (T : Data n d) (x : Point d) :
    Regular (counts T x) ∧ total (group n) (counts T x) = 2^d ∧
      (Thin (counts T x) ∨ ∀ b, counts T x b % 2 = 0) := by
  induction d with
  | zero =>
    rw [empty_count]
    refine ⟨regular_atom _,atom_sum _,Or.inl ?_⟩
    intro b
    rw [atom_eq]
    split <;> omega
  | succ d ih =>
    obtain ⟨p,s,t⟩ := ih T.2 x.2
    rw [count_step]
    refine ⟨regular_step _ p _ _,?_,dichotomy _ p _ _ t⟩
    rw [rise_sum,s,Nat.pow_succ,Nat.mul_two]

theorem even_hits (T : Data n (n+1)) (b : G n) (x : Point (n+1)) :
    tally (book T b) x % 2 = 0 := by
  obtain ⟨_,s,t|t⟩ := properties T x
  · have e := total_le (group n) (counts T x) (fun _ => 1) (fun a _ => t a)
    rw [s,total_const,group_size,Nat.pow_succ] at e
    have : 0 < 2^n := Nat.pow_pos (by omega)
    omega
  · exact t b

theorem attained (T : Data n d) (x : Point d) : ∃ b, 0 < counts T x b := by
  by_cases e : ∃ b, 0 < counts T x b
  · exact e
  have p := total_le (group n) (counts T x) (fun _ => 0)
    (fun a _ => Nat.le_of_not_gt (fun g => e ⟨a,g⟩))
  rw [(properties T x).2.1,total_const] at p
  have : 0 < 2^d := Nat.pow_pos (by omega)
  omega

theorem total_length (T : Data n d) :
    total (group n) (fun b => (book T b).length) = 3^d := by
  induction d with
  | zero =>
    have g : (fun b => (book T b).length) = atom := by
      funext b
      rw [book,atom_eq]
      split <;> rfl
    rw [g,atom_sum]
  | succ d ih =>
    simp only [book,List.length_append,head_len,total_plus]
    rw [shift_sum (fun b => (book T.2 b).length),shift_sum (fun b => (book T.2 b).length),
        ih,Nat.pow_succ]
    omega

end Ternary.Lapwing
