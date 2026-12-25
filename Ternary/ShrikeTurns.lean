import Ternary.ShrikeRedeem

/-! Changing endpoints pays the exposed corners on each individual Boolean cube. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Check (face turns shut)

/-- The two readings of an incomplete corner use the same budget. -/
private theorem swapped (b : Box d) (f : Fin d → Fin d → Nat) :
    sq b (fun i j => f j i) = sq b f := by
  unfold sq ps
  simp only [← sumI_mul]
  rw [switch_axes]
  simp only [Nat.mul_left_comm]

private theorem shifted (P Q : Nat) (L : List (Box d)) (b : Box d) :
    walk P Q b (fun c => sq b (fun i j => expense L b (flip b c j) i j)) =
      walk P Q b (fun c => sq b (expense L b c)) := by
  simp only [sq,walk_ps]
  apply congrArg (ps b)
  funext i
  apply congrArg (ps b)
  funext j
  exact walk_flip P Q b j (fun c => expense L b c i j)

theorem gaps (hb : b ∈ units L c) :
    ps b (fun j => 1-good L c j) = pairs b-goodN L c := by
  have he : ps b (fun j => 1-good L c j) + ps b (good L c) = pairs b*1 := by
    rw [←ps_plus,←ps_const]
    apply congrArg (ps b); funext j
    have := good_bit L c j; omega
  have := Grebe.rate_eq hb
  unfold Grebe.rate at this
  omega

noncomputable def backwards (L : List (Box d)) (b : Box d) (c : Window d) :=
  sumI (fun i => sumI (signal L b (flip b c i) i))

theorem both (P Q : Nat) (L : List (Box d)) (b : Box d) :
    walk P Q b (backwards L b) = walk P Q b (spark L b) := by
  unfold backwards spark
  rw [walk_axes,walk_axes]
  apply congrArg sumI; funext i
  exact walk_flip P Q b i (fun c => sumI (signal L b c i))

theorem expense_bound (hb : b ∈ units L c) :
    sq b (expense L b c) ≤ 2*free L c*(pairs b-goodN L c) + backwards L b c := by
  unfold expense sq
  simp only [ps_plus,ps_left,ps_right,gaps hb]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ps_le b _))
  · apply Nat.le_trans (ps_le b _)
    apply sumI_mono; intro i
    exact ps_le b _

theorem turns_paid (P Q : Nat) (h : Double L) (hb : b ∈ L) :
    walk P Q b (light L b) ≤
      walk P Q b (fun c => 2*free L c*(pairs b-goodN L c) + spark L b c) := by
  have he := walk_mono P Q b (fun c hc =>
    two_directions h (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c))
  have ht := walk_mono P Q b (fun c hc =>
    expense_bound (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c))
  have hf (c : Window d) : sq b (fun i j => expense L b (flip b c i) j i) =
      sq b (fun i j => expense L b (flip b c j) i j) :=
    swapped b (fun i j => expense L b (flip b c j) i j)
  simp only [hf,walk_mul,walk_add,shifted] at he
  rw [walk_add,both] at ht
  rw [walk_add]
  omega

theorem cap (hb : b ∈ units L c) : turns b L c ≤ (pairs b-goodN L c)^2 := by
  rw [←gaps hb,Nat.pow_two]
  unfold turns sq face shut
  rw [←ps_right]
  apply ps_mono
  intro i
  rw [←ps_left]
  apply ps_mono; intro j
  have a := good_bit L (flip b c i) j
  have e := good_bit L (flip b c j) i
  rcases (show good L (flip b c i) j = 0 ∨ good L (flip b c i) j = 1 by omega) with h|h <;>
    rcases (show good L (flip b c j) i = 0 ∨ good L (flip b c j) i = 1 by omega) with g|g <;>
    simp [h,g]

end Ternary.Shrike
