import Ternary.HeronWords

/-! Sum identities for a ternary row of letters. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

open FiberPair

theorem row_le (A : Ax) {f g : Row → Nat} (h : ∀ x, f x ≤ g x) :
    weight A f ≤ weight A g := by
  suffices ∀ x, censusOn A f x ≤ censusOn A g x from this _
  induction A with
  | nil => exact h
  | cons i A ih =>
    intro x
    simp only [censusOn,sum3]
    exact Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)

theorem row_const (A : Ax) (k : Nat) :
    weight A (fun _ => k) = k * 3^A.length := by
  suffices ∀ x, censusOn A (fun _ => k) x = k * 3^A.length from this _
  induction A with
  | nil => simp [censusOn]
  | cons i A ih =>
    intro x
    simp only [censusOn,sum3,ih,List.length_cons,Nat.pow_succ]
    grind

theorem row_total {α : Type} (A : Ax) (l : List α) (f : Row → α → Nat) :
    weight A (fun x => total l (f x)) =
    total l (fun i => weight A (fun x => f x i)) := by
  induction l with
  | nil => simp [row_const]
  | cons i l ih => simp only [total_cons,wt_add,ih]

theorem row_member (A : Ax) (hd : A.Nodup) (f : Row → Nat)
    (h : ∀ x y, (∀ i ∈ A, x i=y i) → f x=f y) (x : Row) : f x ≤ weight A f := by
  induction A generalizing f with
  | nil =>
    have := h x (fun _ => 0) (by simp)
    exact Nat.le_of_eq this
  | cons i A ih =>
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp hd
    rw [wt_cons A f hi]
    have hf (y z : Row) (g : ∀ j ∈ A, y j=z j) :
        f (FiberPair.put y i (x i)) = f (FiberPair.put z i (x i)) := by
      apply h
      intro j hj
      rcases List.mem_cons.mp hj with he | he
      · subst j; simp [FiberPair.put]
      · simp [FiberPair.put,g j he]
    have hh := ih ha (fun y => f (FiberPair.put y i (x i))) hf
    have he : FiberPair.put x i (x i) = x := by
      funext j; unfold FiberPair.put; split
      · subst j; rfl
      · rfl
    rw [he] at hh
    apply Nat.le_trans hh
    have ht (g : Fin 3 → Nat) (a : Fin 3) : g a ≤ sum3 g := by
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with e|e|e <;>
        rw [e] <;> unfold sum3 <;> omega
    exact ht (fun z => weight A (fun y => f (FiberPair.put y i z))) (x i)

theorem stamp_eq (J : List (Fin d)) (v : Window d) (x y : Row)
    (he : ∀ n ∈ names J, x n=y n) : stamp J v x = stamp J v y := by
  apply shares.fixed
  intro i _
  rw [read_stamp,read_stamp]
  split
  · next h => rw [he i.val ((mem_names i).mpr h)]
  · rfl

end Ternary.Heron
