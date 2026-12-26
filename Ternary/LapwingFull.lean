import Ternary.LapwingMass

/-! Thin fibers at the square stage and side-specific actual line counts. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem group_mem (x : G n) : x ∈ group n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [group,words,cross]
    exact List.mem_flatMap.mpr ⟨x.1,by cases x.1 <;> simp,
      List.mem_map.mpr ⟨x.2,ih x.2,rfl⟩⟩

theorem all_one {α : Type} (A : List α) (f : α → Nat)
    (t : ∀ a, f a ≤ 1) (s : total A f = A.length) : ∀ a ∈ A, f a = 1 := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have e := total_le A f (fun _ => 1) (fun v _ => t v)
    rw [total_const] at e
    rw [total_cons,List.length_cons] at s
    have := t a
    intro v m
    rcases List.mem_cons.mp m with h|h
    · rw [h]; omega
    · exact ih (by omega) v h

theorem full (T : Data n n) (x : Point n) (p : Thin (counts T x)) (b : G n) :
    counts T x b = 1 := by
  apply all_one (group n) (counts T x) p _ b (group_mem b)
  rw [(properties T x).2.1,group_size]

theorem small_book (T : Data n (n+1)) :
    ∃ b, 2^n * (book T b).length ≤ 3^(n+1) := by
  apply choose_low (group n)
  · rw [group_size]
    exact Nat.pow_pos (by omega)
  · rw [total_length,group_size,Nat.mul_comm];exact Nat.le_refl _

theorem cut_sum (T : Data n (d+1)) (b : G n) (f : Box (d+1) → Nat) :
    total (book T b) f =
      total (book T.2 (op b T.1.1)) (fun z => f (Side.omitOne 0,z)) +
      total (book T.2 (op b T.1.2)) (fun z => f (Side.omitOne 1,z)) +
      total (book T.2 b) (fun z => f (Side.omitOne 2,z)) := by
  rw [book,join_sum,join_sum]
  rw [head_sum,head_sum,head_sum]

def carriers (A : List (Box (d+1))) (i : Fin (d+1)) (x : Point d) (v : Fin 3) :=
  tally (KiteCore.bucket A i (Side.omitOne v)) x

theorem carrier_sum (A : List (Box (d+1))) (i : Fin (d+1)) (x : Point d) (v : Fin 3) :
    carriers A i x v = total A (fun z => if axis z i = Side.omitOne v
      then hit (shrink z i) x else 0) :=
  KiteCore.bucketSum A i _ (fun z => hit z x)

end Ternary.Lapwing
