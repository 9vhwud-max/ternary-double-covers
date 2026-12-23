import Ternary.Flag
import Ternary.PineTest

/-! Average over all triples, including repeated directions. Every reverse
corner at a window without good directions is visible in this test. -/
namespace Ternary.Chart.Cube
open Lower
variable {d : Nat} (b : Box d)

namespace PineTest
open Gram (Feature directTerm crossTerm)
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
    tr b (fun i j k => 290*(x i*x j + x i*x k + x j*x k)) =
    3 * pairs b * (290*(ps b x)^2) := by
  simp only [tr,ps_plus,ps_const,ps_left,ps_right]
  grind

private theorem right_tr (x : Fin d → Nat) (R : Fin d → Fin d → Nat) :
    tr b (fun i j k => 180*(x i+x j+x k) + 168*(R i j + R i k + R j k)) =
    3 * pairs b * (180*(pairs b * ps b x) + 168*sq b R) := by
  simp only [tr,sq,ps_plus,ps_const,ps_left]
  grind

variable (L : List (Box d))

private def neighbour (c : Window d) (i j : Fin d) := good L (flip b c i) j

def dark (c : Window d) (i j : Fin d) : Nat :=
  if goodN L c = 0 then good L (flip b c i) j * good L (flip b c j) i else 0

private theorem blanks (c : Window d) :
    3 * pairs b * (18*sq b (dark b L c)) ≤
    tr b (fun i j k => 18 * evaluate L b i j k blank c) := by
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

theorem strip_flags (c : Window d) :
    3 * pairs b * ((290*(ps b (good L c))^2 + 18*sq b (dark b L c))) +
      tr b (fun i j k => evaluate L b i j k income c) ≤
    3 * pairs b * (180*(pairs b * ps b (good L c)) + 168*sq b (rectangle L b c)) +
      tr b (fun i j k => evaluate L b i j k outlay c) := by
  have e := flags b (good L c) (neighbour b L c)
  have ed := blanks b L c
  change _ + tr b (fun i j k =>
    (180*(good L c i + good L c j + good L c k) +
     168*(rectangle L b c i j + rectangle L b c i k + rectangle L b c j k)) +
    allThree (crossed (good L c) (neighbour b L c)) i j k) ≤
    _ + tr b (fun i j k =>
      (290*(good L c i * good L c j + good L c i * good L c k + good L c j * good L c k) +
       18 * evaluate L b i j k blank c) +
      allThree (direct (good L c) (neighbour b L c)) i j k)
  rw [add_tr, right_tr, add_tr, add_tr, pairs_tr, Nat.mul_add (3 * pairs b)]
  omega

theorem averaged (P Q : Nat) (hp : 0 < pairs b) :
    walk P Q b (fun c => (290*(ps b (good L c))^2 + 18*sq b (dark b L c))) ≤
    walk P Q b (fun c => 180*(pairs b*ps b (good L c)) + 168*sq b (rectangle L b c)) := by
  have h := ps_mono b (fun i => ps_mono b (fun j => ps_mono b (fun k => cube_walk L b i j k P Q)))
  have ht := walk_mono P Q b (fun c _ => strip_flags b L c)
  rw [walk_add, walk_add] at ht
  simp only [walk_mul P Q b (3 * pairs b)] at ht
  simp only [tr, walk_ps] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*pairs b by omega)
  omega

end PineTest
open PineTest (dark)
variable (L : List (Box d))

theorem pine_walk (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => (290*(goodN L c)^2 + 18*sq b (dark b L c))) ≤
    walk P Q b (fun c => 180*(pairs b*goodN L c) + 168*allSquares b L c) := by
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
    have eh : sq b (dark b L c) = 0 := by
      have ht (x : Fin d → Nat) : ps b x = 0 := by
        have hx : ps b x ≤ ps b (fun _ => sumI x) := ps_mono b (fun i => sumI_ge x i)
        rw [ps_const, hz] at hx
        omega
      exact ht _
    simp [eh]

  have ht := PineTest.averaged b L P Q (Nat.pos_of_ne_zero hz)
  apply Nat.le_trans (walk_mono P Q b (f := fun c => (290*(goodN L c)^2 + 18*sq b (dark b L c)))
    (g := fun c => (290*(ps b (good L c))^2 + 18*sq b (dark b L c))) (fun c hc => Nat.le_of_eq (by rw [e c hc])))
  apply Nat.le_trans ht
  apply walk_mono
  intro c hc
  rw [e c hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr c)) _

end Ternary.Chart.Cube
