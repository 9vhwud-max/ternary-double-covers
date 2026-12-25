import Ternary.GrebeChange

/-! Retain the variation of the degree instead of discarding the entire square. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Flag (evaluate allThree add_tr)
open Check
variable (b : Box d) (L : List (Box d))

theorem one_vertex (c : Window d) :
    720*(13*pairs b*(rate L b c)^2 + (power L b c + returnPower b L c)) +
      tr b (fun i j k => evaluate L b i j k income c) ≤
    720*(pairs b*(8*(pairs b * rate L b c) + 8*sq b (rectangle L b c))) +
      tr b (fun i j k => evaluate L b i j k outlay c) := by
  have e := flags b (good L c) (atFlip b L c)
  have ed := diffs b L c
  change _ + tr b (fun i j k =>
    240*((8*(good L c i + good L c j + good L c k) +
     8*(rectangle L b c i j + rectangle L b c i k + rectangle L b c j k)) +
    allThree (diff b L c) i j k) +
    allThree (crossed (good L c) (atFlip b L c)) i j k) ≤
    _ + tr b (fun i j k =>
      240*(13*(good L c i * good L c j + good L c i * good L c k + good L c j * good L c k) +
        allThree (same b L c) i j k) +
      allThree (direct (good L c) (atFlip b L c)) i j k)
  rw [add_tr, tr_mul, add_tr, right_tr, add_tr, tr_mul, add_tr, left_tr]
  unfold rate
  grind

/-- Keep the rising half of the degree-change square on both readings
of an edge. The sum is over marks of b, including singleton coordinates. -/
theorem energy (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => 13*pairs b*(goodN L c)^2 + 2*power L b c) ≤
    walk P Q b (fun c => pairs b*(8*(pairs b * goodN L c) + 8*allSquares b L c)) := by
  have h := orbit_all b L P Q
  have e := walk_mono P Q b (fun c _ => one_vertex b L c)
  rw [walk_add,walk_add,walk_mul,walk_mul] at e
  have ed : walk P Q b (fun c => 13*pairs b*(rate L b c)^2 +
      (power L b c + returnPower b L c)) ≤
      walk P Q b (fun c => pairs b*(8*(pairs b * rate L b c) + 8*sq b (rectangle L b c))) := by
    omega
  have hd : walk P Q b (fun c => 13*pairs b*(goodN L c)^2 + 2*power L b c) =
      walk P Q b (fun c => 13*pairs b*(rate L b c)^2 +
        (power L b c + returnPower b L c)) := by
    rw [walk_add,walk_add,walk_mul P Q b 2,walk_add P Q b (power L b),both_sides]
    have ha : walk P Q b (fun c => 13*pairs b*(rate L b c)^2) =
        walk P Q b (fun c => 13*pairs b*(goodN L c)^2) := by
      apply Nat.le_antisymm <;> apply walk_mono <;> intro c hc <;>
        rw [rate_eq (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c)] <;> exact Nat.le_refl _
    omega
  rw [hd]
  apply Nat.le_trans ed
  apply walk_mono
  intro c hc
  have hr : sq b (rectangle L b c) ≤ allSquares b L c := by
    unfold sq allSquares
    apply Nat.le_trans (ps_le b _)
    apply sumI_mono; intro i; exact ps_le b _
  rw [rate_eq (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)

end Ternary.Grebe
