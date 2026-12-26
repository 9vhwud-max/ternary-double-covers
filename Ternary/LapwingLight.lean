import Ternary.LapwingBound

/-! A triangle of omission classes is exactly a line of three light points in an AP grid. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem project_hit (z : Box (d+1)) (x : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit z (extendAt x i v) = (axis z i).hit v * hit (shrink z i) x := by
  induction d with
  | zero => rw [show i = 0 by omega]; rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change z.1.hit x.1 * hit z.2 (extendAt x.2 j v) =
        (axis z.2 j).hit v * (z.1.hit x.1 * hit (shrink z.2 j) x.2)
      rw [ih,Nat.mul_left_comm]

theorem only_pair (z : Box d) (h : Wall.AllPair z) (i : Fin d) :
    ∃ v, axis z i = Side.omitOne v := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [Wall.AllPair] at h
    cases e : z.1 with
    | one a => rw [e] at h; contradiction
    | omitOne a =>
      rw [e] at h
      cases i using Fin.cases with
      | zero => exact ⟨a,e⟩
      | succ j => exact ih z.2 h j

theorem line_load (A : List (Box (d+1))) (h : ∀ z ∈ A, Wall.AllPair z)
    (i : Fin (d+1)) (x : Point d) (v : Fin 3) :
    tally A (extendAt x i v) =
      (Side.omitOne 0).hit v * carriers A i x 0 +
      (Side.omitOne 1).hit v * carriers A i x 1 +
      (Side.omitOne 2).hit v * carriers A i x 2 := by
  rw [carrier_sum,carrier_sum,carrier_sum]
  change total A (fun z => hit z (extendAt x i v)) = _
  rw [← total_scale,← total_scale,← total_scale,← total_plus,← total_plus]
  induction A with
  | nil => rfl
  | cons z A ih =>
    obtain ⟨a,e⟩ := only_pair z (h z List.mem_cons_self) i
    rw [total_cons,total_cons,ih (fun w m => h w (List.mem_cons_of_mem z m)),project_hit,e]
    have k : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases k with rfl|rfl|rfl <;> simp

theorem light (A : List (Box (d+1))) (h : ∀ z ∈ A, Wall.AllPair z)
    (i : Fin (d+1)) (x : Point d) :
    tri A i x = 1 ↔ ∀ v, tally A (extendAt x i v) = 2 := by
  constructor
  · intro t v
    unfold tri at t
    split at t
    next e =>
      rw [line_load A h i x v,e.1,e.2.1,e.2.2]
      revert v;decide
    next => contradiction
  · intro t
    have a := t 0
    have b := t 1
    have c := t 2
    simp [line_load A h i x,Side.hit] at a b c
    unfold tri
    split
    · rfl
    · omega

end Ternary.Lapwing
