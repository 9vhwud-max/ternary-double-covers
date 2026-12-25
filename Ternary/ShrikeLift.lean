import Ternary.ShrikeOrbit

/-! Keep the opposite open corners times the number of good edges at the root. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
namespace Check
open Flag (evaluate allThree add_tr)
open PineTest (blank dark)
open Grebe (rate rate_eq)
variable (b : Box d) (L : List (Box d))

def face (c : Window d) (i j : Fin d) :=
  shut (good L c i) (good L c j) (good L (flip b c i) j) (good L (flip b c j) i)
def turns (c : Window d) := sq b (face b L c)

private theorem blanks (c : Window d) :
    3 * pairs b * (141*sq b (dark b L c)) ≤
    tr b (fun i j k => 141 * evaluate L b i j k blank c) := by
  by_cases h : goodN L c = 0
  · have z (i : Fin d) : good L c i = 0 := by
      have hi := sumI_ge (good L c) i
      unfold goodN at h
      omega
    let R := dark b L c
    have ee (i j k : Fin d) : evaluate L b i j k blank c =
        R i j + R i k + R j k := by
      simp only [Flag.evaluate, blank, R, dark, z, h, ite_true, Nat.zero_add]
    simp only [ee, tr, ps_left, ps_plus, ps_const, sq, R]
    exact Nat.le_of_eq (by grind)
  · have zz : dark b L c = fun _ _ => 0 := by funext i j; simp [dark, h]
    simp [zz, sq, ps_const]

theorem shine_tr (c : Window d) :
    tr b (fun i j k => 1400 * evaluate L b i j k shine c) =
      3 * (1400 * (rate L b c * turns b L c)) := by
  have he (i j k : Fin d) : evaluate L b i j k shine c =
      good L c k * face b L c i j + good L c j * face b L c i k +
        good L c i * face b L c j k := rfl
  simp only [he,tr,turns,sq,ps_plus,ps_left,ps_right,rate]
  grind

theorem strip (c : Window d) :
    3*(pairs b*(1500*(rate L b c)^2 + 141*sq b (dark b L c))) +
      tr b (fun i j k => evaluate L b i j k income c) ≤
    3*(pairs b*(892*(pairs b * rate L b c) + 1021*sq b (rectangle L b c)) +
      1400*(rate L b c * turns b L c)) +
      tr b (fun i j k => evaluate L b i j k outlay c) := by
  let y := fun i j => good L (flip b c i) j
  have e := flags b (good L c) y
  have ed := blanks b L c
  change _ + tr b (fun i j k =>
    (892*(good L c i + good L c j + good L c k) +
     1021*(rectangle L b c i j + rectangle L b c i k + rectangle L b c j k) +
     1400 * evaluate L b i j k shine c) +
    allThree (crossed (good L c) y) i j k) ≤
    _ + tr b (fun i j k =>
      (1500*(good L c i * good L c j + good L c i * good L c k + good L c j * good L c k) +
       141 * evaluate L b i j k blank c) +
      allThree (direct (good L c) y) i j k)
  rw [add_tr, add_tr, right_tr, shine_tr, add_tr, add_tr, left_tr]
  unfold rate
  grind

theorem energy (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => pairs b*(1500*(goodN L c)^2 + 141*sq b (dark b L c))) ≤
    walk P Q b (fun c => pairs b*(892*(pairs b*goodN L c) + 1021*allSquares b L c) +
      1400*(goodN L c * turns b L c)) := by
  have h := orbit_all b L P Q
  have e := walk_mono P Q b (fun c _ => strip b L c)
  rw [walk_add, walk_add, walk_mul P Q b 3, walk_mul P Q b 3] at e
  have ed : walk P Q b (fun c => pairs b*(1500*(rate L b c)^2 + 141*sq b (dark b L c))) ≤
      walk P Q b (fun c => pairs b*(892*(pairs b*rate L b c) + 1021*sq b (rectangle L b c)) +
        1400*(rate L b c * turns b L c)) := by omega
  have hd : walk P Q b (fun c => pairs b*(1500*(rate L b c)^2 + 141*sq b (dark b L c))) =
      walk P Q b (fun c => pairs b*(1500*(goodN L c)^2 + 141*sq b (dark b L c))) := by
    apply Nat.le_antisymm <;> apply walk_mono <;> intro c hc <;>
      rw [rate_eq (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c)] <;> exact Nat.le_refl _
  rw [hd] at ed
  apply Nat.le_trans ed
  apply walk_mono
  intro c hc
  have hr : sq b (rectangle L b c) ≤ allSquares b L c := by
    unfold sq allSquares
    apply Nat.le_trans (ps_le b _)
    apply sumI_mono; intro i; exact ps_le b _
  rw [rate_eq (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)) _

end Check

end Ternary.Shrike
