import Ternary.KittiwakeModes

/-! Finite products and two one-sided averaging principles. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

variable {α β : Type}

def cross (A : List α) (B : List β) : List (α × β) :=
  A.flatMap fun a => B.map fun b => (a,b)

theorem join_sum (A B : List α) (f : α → Nat) :
    total (A ++ B) f = total A f + total B f := by
  simp [total]

theorem map_sum (A : List α) (f : α → β) (g : β → Nat) :
    total (A.map f) g = total A (fun a => g (f a)) := by
  simp [total,Function.comp_def]

theorem cross_sum (A : List α) (B : List β) (f : α × β → Nat) :
    total (cross A B) f = total A (fun a => total B (fun b => f (a,b))) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [cross,List.flatMap_cons,join_sum,map_sum,total_cons] at *; rw [ih]

theorem cross_size (A : List α) (B : List β) :
    (cross A B).length = A.length * B.length := by
  induction A with
  | nil => simp [cross]
  | cons a A ih =>
    simp only [cross,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega

theorem flip_sum (A : List α) (B : List β) (f : α → β → Nat) :
    total A (fun a => total B (f a)) = total B (fun b => total A (fun a => f a b)) := by
  induction A with
  | nil => simp [total_const]
  | cons a A ih => simp only [total_cons,total_plus,ih]

def words (A : List α) : (k : Nat) → List (Word α k)
  | 0 => [()]
  | k+1 => cross A (words A k)

theorem words_size (A : List α) (k : Nat) : (words A k).length = A.length^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words]
                 exact (cross_size A (words A k)).trans (by rw [ih,Nat.pow_succ,Nat.mul_comm])

theorem words_step (A : List α) (f : Word α (d+1) → Nat) :
    total (words A (d+1)) f = total A (fun a => total (words A d) (fun t => f (a,t))) :=
  cross_sum A (words A d) f

theorem choose_high (A : List α) (pos : 0 < A.length) (f : α → Nat) (b r : Nat)
    (h : b * A.length ≤ r * total A f) : ∃ a, b ≤ r * f a := by
  by_cases e : ∃ a, b ≤ r * f a
  · exact e
  have k : total A (fun a => r*f a + 1) ≤ total A (fun _ => b) := by
    apply total_le
    intro a _
    exact Nat.lt_of_not_ge fun g => e ⟨a,g⟩
  rw [total_plus,total_scale,total_const,total_const] at k
  omega

theorem choose_low (A : List α) (pos : 0 < A.length) (f : α → Nat) (b r : Nat)
    (h : r * total A f ≤ b * A.length) : ∃ a, r * f a ≤ b := by
  by_cases e : ∃ a, r * f a ≤ b
  · exact e
  have k : total A (fun _ => b+1) ≤ total A (fun a => r*f a) := by
    apply total_le
    intro a _
    exact Nat.lt_of_not_ge fun g => e ⟨a,g⟩
  rw [total_const,total_scale,Nat.succ_mul] at k
  omega

end Ternary.Lapwing
