import Ternary.FlagWalk

/-! Summing a marked-edge flag product over the two auxiliary axes
gives a square. Thus the local flag terms can be discarded after
averaging, with no independence hypothesis on the edge marks. -/
namespace Ternary.Chart.Cube
open Lower
variable {d : Nat} (b : Box d)

namespace Flag
private theorem swap_sum {n : Nat} (f : Fin n → Fin d → Nat) :
    sumI (fun i => sumI (f i)) = sumI (fun j => sumI (fun i => f i j)) := by
  induction n with
  | zero => simp [sumI, sumI_zero]
  | succ n ih =>
    rw [sumI]
    simp only [sumI, sumI_add]
    exact congrArg (_ + ·) (ih fun i => f i.succ)

private theorem swap_ps (f : Fin d → Fin d → Nat) :
    ps b (fun i => ps b (f i)) = ps b (fun j => ps b (fun i => f i j)) := by
  unfold ps
  simp only [← sumI_mul]
  rw [swap_sum]
  simp only [Nat.mul_left_comm]

theorem swap_left (f : Fin d → Fin d → Fin d → Nat) :
    tr b (fun i j k => f j i k) = tr b f := by
  unfold tr
  exact swap_ps b (fun i j => ps b (f j i))

theorem swap_right (f : Fin d → Fin d → Fin d → Nat) :
    tr b (fun i j k => f i k j) = tr b f := by
  unfold tr
  apply congrArg (ps b)
  funext i
  exact (swap_ps b (f i)).symm

private def allThree (f : Fin d → Fin d → Fin d → Nat) (i j k : Fin d) :=
  f i j k + f j i k + f k i j

private theorem sum_three (f : Fin d → Fin d → Fin d → Nat) :
    tr b (allThree f) = 3 * tr b f := by
  have hs := (swap_right b (fun i j k => f j i k)).trans (swap_left b f)
  have ea (g h : Fin d → Fin d → Fin d → Nat) :
      tr b (fun i j k => g i j k + h i j k) = tr b g + tr b h := by
    simp only [tr,ps_plus]
  rw [show allThree f = (fun i j k => f i j k + f j i k + f k i j) from rfl,
    ea, ea, hs, swap_left]
  omega

private theorem square (x y : Nat) : x*y + y*x ≤ x*x + y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind

private theorem products (f g a c z : Fin d → Nat) (x : Nat) :
    ps b (fun j => ps b fun k => term x (f j) (a k) (g j) (c k) (z j) (z k)) =
    x * (4 * (ps b (fun j => (1-z j)*f j) * ps b (fun k => (1-z k)*a k) +
              ps b (fun j => (1-z j)*g j) * ps b (fun k => (1-z k)*c k)) +
         3 * (ps b (fun j => z j*f j) * ps b (fun k => z k*a k) +
              ps b (fun j => z j*g j) * ps b (fun k => z k*c k))) := by
  have expand (j k : Fin d) :
      term x (f j) (a k) (g j) (c k) (z j) (z k) =
      x * (4 * (((1-z j)*f j)*((1-z k)*a k) + ((1-z j)*g j)*((1-z k)*c k)) +
           3 * ((z j*f j)*(z k*a k) + (z j*g j)*(z k*c k))) := by
    unfold term; grind
  simp only [expand, ps_plus, ps_left, ps_right]

private def direct (x : Fin d → Nat) (y : Fin d → Fin d → Nat) (i j k : Fin d) :=
  term (x i) (x j) (x k) (y i j) (y i k) (y j i) (y k i)

private def crossed (x : Fin d → Nat) (y : Fin d → Fin d → Nat) (i j k : Fin d) :=
  term (x i) (x j) (y i k) (y i j) (x k) (y j i) (y k i)

private theorem flags (x : Fin d → Nat) (y : Fin d → Fin d → Nat) :
    tr b (allThree (crossed x y)) ≤ tr b (allThree (direct x y)) := by
  rw [sum_three, sum_three]
  apply Nat.mul_le_mul_left
  apply ps_mono
  intro i
  unfold crossed direct
  rw [products b x (y i) (y i) x (fun j => y j i), products b x (y i) x (y i) (fun j => y j i)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (square _ _)) (Nat.mul_le_mul_left _ (square _ _)))

theorem add_tr (g h : Fin d → Fin d → Fin d → Nat) :
    tr b (fun i j k => g i j k + h i j k) = tr b g + tr b h := by
  simp only [tr,ps_plus]

private theorem pairs_tr (x : Fin d → Nat) :
    tr b (fun i j k => 30*(x i*x j + x i*x k + x j*x k)) =
    3 * pairs b * (30*(ps b x)^2) := by
  simp only [tr,ps_plus,ps_const,ps_left,ps_right]
  grind

private theorem right_tr (x : Fin d → Nat) (R : Fin d → Fin d → Nat) :
    tr b (fun i j k => 19*(x i+x j+x k) + 20*(R i j + R i k + R j k)) =
    3 * pairs b * (19*(pairs b * ps b x) + 20*sq b R) := by
  simp only [tr,sq,ps_plus,ps_const,ps_left]
  grind

variable (L : List (Box d))

private def neighbour (c : Window d) (i j : Fin d) := good L (flip b c i) j

theorem strip_flags (c : Window d) :
    3 * pairs b * (30*(ps b (good L c))^2) +
      tr b (fun i j k => evaluate L b i j k income c) ≤
    3 * pairs b * (19*(pairs b * ps b (good L c)) + 20*sq b (rectangle L b c)) +
      tr b (fun i j k => evaluate L b i j k outlay c) := by
  have e := flags b (good L c) (neighbour b L c)
  change _ + tr b (fun i j k =>
    (19*(good L c i + good L c j + good L c k) +
     20*(rectangle L b c i j + rectangle L b c i k + rectangle L b c j k)) +
    allThree (crossed (good L c) (neighbour b L c)) i j k) ≤
    _ + tr b (fun i j k =>
      30*(good L c i * good L c j + good L c i * good L c k + good L c j * good L c k) +
      allThree (direct (good L c) (neighbour b L c)) i j k)
  rw [add_tr, right_tr, add_tr, pairs_tr]
  omega

theorem averaged (P Q : Nat) (hp : 0 < pairs b) :
    walk P Q b (fun c => 30*(ps b (good L c))^2) ≤
    walk P Q b (fun c => 19*(pairs b*ps b (good L c)) + 20*sq b (rectangle L b c)) := by
  have h := ps_mono b (fun i => ps_mono b (fun j => ps_mono b (fun k => cube_walk L b i j k P Q)))
  have ht := walk_mono P Q b (fun c _ => strip_flags b L c)
  rw [walk_add, walk_add] at ht
  simp only [walk_mul P Q b (3 * pairs b)] at ht
  simp only [tr, walk_ps] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*pairs b by omega)
  omega

end Flag
variable (L : List (Box d))

theorem flag_walk (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => 30*(goodN L c)^2) ≤
    walk P Q b (fun c => 19*(pairs b*goodN L c) + 20*allSquares b L c) := by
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

  have ht := Flag.averaged b L P Q (Nat.pos_of_ne_zero hz)
  apply Nat.le_trans (walk_mono P Q b (f := fun c => 30*(goodN L c)^2)
    (g := fun c => 30*(ps b (good L c))^2) (fun c hc => Nat.le_of_eq (by rw [e c hc])))
  apply Nat.le_trans ht
  apply walk_mono
  intro c hc
  rw [e c hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr c)) _

end Ternary.Chart.Cube
