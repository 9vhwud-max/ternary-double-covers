import Ternary.CubeWalk

/-! Second moments of the number of good directions. Sampling axes with
replacement avoids exceptional cases for small numbers of pair sides. -/
namespace Ternary.Chart.Cube
open Lower
variable {d : Nat} (b : Box d)

def ps (f : Fin d → Nat) := sumI (fun i => pairDir b i * f i)

theorem ps_mono {f g : Fin d → Nat} (h : ∀ i, f i ≤ g i) : ps b f ≤ ps b g :=
  sumI_mono fun i => Nat.mul_le_mul_left _ (h i)

theorem ps_le (f : Fin d → Nat) : ps b f ≤ sumI f := by
  apply sumI_mono
  intro i
  unfold pairDir
  cases axis b i <;> simp [isPair]

theorem ps_const (a : Nat) : ps b (fun _ => a) = pairs b*a := by
  unfold ps pairDir
  simpa only [Nat.mul_comm a, sumI_pairs] using
    sumI_mul a (fun i => isPair (axis b i))

theorem ps_plus (f g : Fin d → Nat) :
    ps b (fun i => f i + g i) = ps b f + ps b g := by simp only [ps,Nat.mul_add,sumI_add]

theorem ps_left (f : Fin d → Nat) (a : Nat) :
    ps b (fun i => a*f i) = a * ps b f := by
  unfold ps
  rw [← sumI_mul]
  apply congrArg sumI; funext i; exact Nat.mul_left_comm _ _ _

theorem ps_right (f : Fin d → Nat) (a : Nat) :
    ps b (fun i => f i*a) = ps b f * a := by
  simpa only [Nat.mul_comm a] using ps_left b f a

theorem walk_ps (P Q : Nat) (f : Fin d → Window d → Nat) :
    walk P Q b (fun c => ps b (fun i => f i c)) =
    ps b (fun i => walk P Q b (f i)) := by
  simp only [ps, walk_axes, walk_mul]

def tr (f : Fin d → Fin d → Fin d → Nat) :=
  ps b fun i => ps b fun j => ps b fun k => f i j k

def miss (x : Fin d → Nat) (i : Fin d) := 1-x i
def sq (f : Fin d → Fin d → Nat) := ps b fun i => ps b (f i)

theorem moment_loss (x : Fin d → Nat) :
    tr b (fun i j k => loss (x i) (x j) (x k)) =
      18*pairs b*(ps b x)^2 + 3*ps b x*(ps b (miss x))^2 := by
  unfold tr loss miss
  simp only [ps_plus, ps_const, ps_left, ps_right]
  grind

theorem moment_gain (x : Fin d → Nat) (R : Fin d → Fin d → Nat) :
    tr b (fun i j k => gain (x i) (x j) (x k) (R i j) (R i k) (R j k)) =
      12*pairs b*(pairs b*ps b x) + 9*pairs b*sq b R := by
  unfold tr gain sq
  simp only [ps_plus, ps_const, ps_left]
  grind

variable (L : List (Box d))

theorem averaged (P Q : Nat) :
    walk P Q b (fun c => 18*pairs b*(ps b (good L c))^2 +
      3*ps b (good L c)*(ps b (miss (good L c)))^2) ≤
    walk P Q b (fun c => 12*pairs b*(pairs b*ps b (good L c)) +
      9*pairs b*sq b (rectangle L b c)) := by
  have h := ps_mono b (fun i => ps_mono b (fun j => ps_mono b (fun k => cube_walk L b i j k P Q)))
  have he (c : Window d) := moment_loss b (good L c)
  have hf (c : Window d) := moment_gain b (good L c) (rectangle L b c)
  simp only [← he, ← hf, tr, walk_ps]
  exact h

private theorem sq_diff (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h; grind

/-- Tangent to (1-p)^2 at p = 2/3. -/
theorem tangent (x : Fin d → Nat) (hx : ∀ i, x i < 2) :
    3*pairs b*(48*(ps b x)^2) + 15*pairs b*(pairs b*ps b x) ≤
      9*(18*pairs b*(ps b x)^2 + 3*ps b x*(ps b (miss x))^2) := by
  have e : pairs b = ps b x + ps b (miss x) := by
    rw [← ps_plus]
    have z : (fun i => x i + miss x i) = fun _ => 1 := by
      funext i; unfold miss; have := hx i; omega
    rw [z, ps_const, Nat.mul_one]
  have h := Nat.mul_le_mul_left (3*ps b x) (sq_diff (ps b x) (2*ps b (miss x)))
  rw [e]
  grind

def allSquares (c : Window d) := sumI fun i => sumI (rectangle L b c i)

theorem square_walk (P Q : Nat) (hb : b ∈ L) :
    walk P Q b (fun c => 48*(goodN L c)^2) ≤
    walk P Q b (fun c => 31*(pairs b*goodN L c) + 27*allSquares b L c) := by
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
  have hl := walk_mono P Q b (fun c _ => tangent b (good L c) (good_bit L c))
  have hu := Nat.le_trans hl (Nat.le_trans (Nat.le_of_eq (walk_mul P Q b _ _))
    (Nat.mul_le_mul_left _ (averaged b L P Q)))
  simp only [walk_add, walk_mul] at hu
  have ht : walk P Q b (fun c => 48*(ps b (good L c))^2) ≤
      walk P Q b (fun c => 31*(pairs b*ps b (good L c)) + 27*sq b (rectangle L b c)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*pairs b by omega)
    simp only [walk_add, walk_mul]
    grind
  apply Nat.le_trans (walk_mono P Q b (f := fun c => 48*(goodN L c)^2)
    (g := fun c => 48*(ps b (good L c))^2) (fun c hc => Nat.le_of_eq (by rw [e c hc])))
  apply Nat.le_trans ht
  apply walk_mono
  intro c hc
  rw [e c hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr c)) _

end Ternary.Chart.Cube
