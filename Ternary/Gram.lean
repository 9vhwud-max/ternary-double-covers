import Ternary.Flag
import Ternary.GramTest

/-!
# Averaging the eleven signed squares
The generic orbit check includes coincident directions, so each row,
summed over the two auxiliary indices, gives a genuine square.
-/
namespace Ternary.Chart.Cube
open Lower
variable {d : Nat} (b : Box d)

namespace Gram
open Flag (evaluate allThree sum_three add_tr)

private theorem cube_walk (L : List (Box d)) (b : Box d) (i j k : Fin d) (P Q : Nat) :
    walk P Q b (evaluate L b i j k outlay) ≤ walk P Q b (evaluate L b i j k income) := by
  have h := walk_mono P Q b (fun c _ => Flag.orbit_check L b i j k outlay income vertices c)
  rw [average, average] at h
  omega

private theorem products (x : Nat) (y a c : Fin d → Nat) (rs : List Feature) :
    ps b (fun j => ps b fun k => crossTerm x (y j) (y k) (a j) (a k) (c j) (c k) rs) ≤
    ps b (fun j => ps b fun k => directTerm x (y j) (y k) (a j) (a k) (c j) (c k) rs) := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [crossTerm, directTerm, ps_plus, ps_left, ps_right]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Flag.square _ _)) ih

private def direct (x : Fin d → Nat) (y : Fin d → Fin d → Nat) (i j k : Fin d) :=
  directTerm (x i) (x j) (x k) (y i j) (y i k) (y j i) (y k i) rows

private def crossed (x : Fin d → Nat) (y : Fin d → Fin d → Nat) (i j k : Fin d) :=
  crossTerm (x i) (x j) (x k) (y i j) (y i k) (y j i) (y k i) rows

private theorem flags (x : Fin d → Nat) (y : Fin d → Fin d → Nat) :
    tr b (allThree (crossed x y)) ≤ tr b (allThree (direct x y)) := by
  rw [sum_three, sum_three]
  apply Nat.mul_le_mul_left
  apply ps_mono
  intro i
  exact products b (x i) x (y i) (fun j => y j i) rows

private theorem pairs_tr (x : Fin d → Nat) :
    tr b (fun i j k => 246*(x i*x j + x i*x k + x j*x k)) =
    3 * pairs b * (246*(ps b x)^2) := by
  simp only [tr,ps_plus,ps_const,ps_left,ps_right]
  grind

private theorem right_tr (x : Fin d → Nat) (R : Fin d → Fin d → Nat) :
    tr b (fun i j k => 152*(x i+x j+x k) + 152*(R i j + R i k + R j k)) =
    3 * pairs b * (152*(pairs b * ps b x) + 152*sq b R) := by
  simp only [tr,sq,ps_plus,ps_const,ps_left]
  grind

variable (L : List (Box d))

private def neighbour (c : Window d) (i j : Fin d) := good L (flip b c i) j

theorem strip_flags (c : Window d) :
    3 * pairs b * (246*(ps b (good L c))^2) +
      tr b (fun i j k => evaluate L b i j k income c) ≤
    3 * pairs b * (152*(pairs b * ps b (good L c)) + 152*sq b (rectangle L b c)) +
      tr b (fun i j k => evaluate L b i j k outlay c) := by
  have e := flags b (good L c) (neighbour b L c)
  change _ + tr b (fun i j k =>
    (152*(good L c i + good L c j + good L c k) +
     152*(rectangle L b c i j + rectangle L b c i k + rectangle L b c j k)) +
    allThree (crossed (good L c) (neighbour b L c)) i j k) ≤
    _ + tr b (fun i j k =>
      246*(good L c i * good L c j + good L c i * good L c k + good L c j * good L c k) +
      allThree (direct (good L c) (neighbour b L c)) i j k)
  rw [add_tr, right_tr, add_tr, pairs_tr]
  omega

theorem averaged (P Q : Nat) (hp : 0 < pairs b) :
    walk P Q b (fun c => 246*(ps b (good L c))^2) ≤
    walk P Q b (fun c => 152*(pairs b*ps b (good L c)) + 152*sq b (rectangle L b c)) := by
  have h := ps_mono b (fun i => ps_mono b (fun j => ps_mono b (fun k => cube_walk L b i j k P Q)))
  have ht := walk_mono P Q b (fun c _ => strip_flags b L c)
  rw [walk_add, walk_add] at ht
  simp only [walk_mul P Q b (3 * pairs b)] at ht
  simp only [tr, walk_ps] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*pairs b by omega)
  omega

end Gram
variable (L : List (Box d))

private theorem doubled_walk (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => 246*(goodN L c)^2) ≤
    walk P Q b (fun c => 152*(pairs b*goodN L c) + 152*allSquares b L c) := by
  have e (c : Window d) (hc : vol c b = 1) : goodN L c = ps b (good L c) := by
    unfold goodN ps
    apply congrArg sumI; funext i
    have := good_pair b c i (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩)
    unfold pairDir at *
    cases h : axis b i <;> simp [h,isPair] at * <;> omega
  have hr (c : Window d) : sq b (rectangle L b c) ≤ allSquares b L c := by
    unfold sq allSquares
    apply Nat.le_trans (ps_le b _)
    apply sumI_mono; intro i; exact ps_le b _
  by_cases hz : pairs b = 0
  · apply walk_mono
    intro c hc
    have hp : ps b (good L c) ≤ pairs b * 1 := by
      rw [← ps_const]; exact ps_mono b fun i => Nat.le_of_lt_succ (good_bit L c i)
    rw [e c hc, show ps b (good L c) = 0 by omega]
    simp

  have ht := Gram.averaged b L P Q (Nat.pos_of_ne_zero hz)
  apply Nat.le_trans (walk_mono P Q b (f := fun c => 246*(goodN L c)^2)
    (g := fun c => 246*(ps b (good L c))^2) (fun c hc => Nat.le_of_eq (by rw [e c hc])))
  apply Nat.le_trans ht
  apply walk_mono
  intro c hc
  rw [e c hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr c)) _

theorem gram_walk (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => 123*(goodN L c)^2) ≤
    walk P Q b (fun c => 76*(pairs b*goodN L c) + 76*allSquares b L c) := by
  have h := doubled_walk b L P Q hb
  simp only [walk_add, walk_mul] at h ⊢
  omega

end Ternary.Chart.Cube
