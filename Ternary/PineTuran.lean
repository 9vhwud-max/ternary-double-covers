import Ternary.Routing

/-! A weighted Turán count, without an underlying finite-set library. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

theorem switch_axes {m : Nat} (f : Fin m → Fin d → Nat) :
    sumI (fun i => sumI (f i)) = sumI (fun j => sumI (fun i => f i j)) := by
  induction m with
  | zero => simp [sumI, sumI_zero]
  | succ m ih =>
    rw [sumI]
    simp only [sumI, sumI_add]
    exact congrArg (_ + ·) (ih fun i => f i.succ)

theorem twice (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

namespace Graph
variable (e : Fin d → Fin d → Nat) (w u : Fin d → Nat)

def nb (x : Fin d) := fun i => w i * e x i
def degree (x : Fin d) := sumI (nb e w x)
def cost := sumI (fun i => w i * degree e w i)

private theorem max_support (f : Fin d → Nat) :
    (∀ i, w i = 0) ∨ ∃ x, 0 < w x ∧ ∀ i, 0 < w i → f i ≤ f x := by
  induction d with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ n ih =>
    rcases ih (fun i => w i.succ) (fun i => f i.succ) with h|⟨x,hx,hm⟩
    · by_cases h0 : w 0 = 0
      · exact Or.inl (fun i => Fin.cases h0 h i)
      refine Or.inr ⟨0,by omega,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => Nat.le_refl _
      | succ j => simp [h]
    · by_cases h : 0 < w 0 ∧ f x.succ ≤ f 0
      · refine Or.inr ⟨0,h.1,?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact fun _ => Nat.le_refl _
        | succ j => exact fun hj => Nat.le_trans (hm j hj) h.2
      · refine Or.inr ⟨x.succ,hx,?_⟩
        intro i
        cases i using Fin.cases with
        | zero => omega
        | succ j => exact hm j

private theorem swap (sym : ∀ i j, e i j = e j i) :
    sumI (fun i => w i * degree e u i) = sumI (fun i => u i * degree e w i) := by
  unfold degree nb
  simp only [← sumI_mul]
  rw [switch_axes]
  apply congrArg sumI; funext i
  apply congrArg sumI; funext j
  rw [sym j i, Nat.mul_left_comm]

private theorem split (sym : ∀ i j, e i j = e j i)
    (hu : ∀ i, u i ≤ w i) (D : Nat)
    (hm : ∀ i, 0 < w i → degree e w i ≤ D) :
    cost e w + 2*D*sumI u ≤ cost e u + 2*D*sumI w := by
  have ht (i : Fin d) :
      w i * degree e w i + w i * degree e u i + 2*D*u i ≤
      u i * degree e w i + u i * degree e u i + 2*D*w i := by
    have hd : degree e u i ≤ degree e w i :=
      sumI_mono (fun j => Nat.mul_le_mul_right _ (hu j))
    have hl := hu i
    by_cases h : w i = 0
    · rw [h,show u i = 0 by omega]; simp
    have hx := hm i (by omega)
    obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hl
    have hf := Nat.mul_le_mul_left t (show degree e w i + degree e u i ≤ 2*D by omega)
    rw [he]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm t] at hf ⊢
    omega
  have hz := sumI_mono ht
  simp only [sumI_add,sumI_mul] at hz
  rw [swap e w u sym] at hz
  unfold cost
  omega

theorem nb_le (bit : ∀ i j, e i j ≤ 1) (i j : Fin d) : nb e w i j ≤ w j := by
  simpa [nb] using Nat.mul_le_mul_left (w j) (bit i j)

theorem triangle_free (bit : ∀ i j, e i j ≤ 1) (sym : ∀ i j, e i j = e j i)
    (no3 : ∀ i j k, 0 < w i → 0 < w j → 0 < w k →
      0 < e i j → 0 < e i k → 0 < e j k → False) :
    2 * cost e w ≤ (sumI w)^2 := by
  rcases max_support w (degree e w) with hz|⟨x,hx,hm⟩
  · simp [cost,hz,sumI_zero]
  have hz : cost e (nb e w x) = 0 := by
    have h (i : Fin d) : nb e w x i * degree e (nb e w x) i = 0 := by
      by_cases hi : nb e w x i = 0
      · simp [hi]
      have ha := Nat.pos_of_ne_zero hi
      unfold nb at ha
      have ht (j : Fin d) : nb e (nb e w x) i j = 0 := by
        unfold nb
        by_cases h1 : w j = 0 ∨ e x j = 0 ∨ e i j = 0
        · rcases h1 with h|h|h <;> simp [h]
        have h2 : w i ≠ 0 ∧ e x i ≠ 0 := by
          constructor <;> intro he <;> simp [he] at ha
        exact (no3 x i j hx (by omega) (by omega) (by omega) (by omega) (by omega)).elim
      rw [degree, funext ht, sumI_zero, Nat.mul_zero]
    simp only [cost, h, sumI_zero]
  have he := split e w (nb e w x) sym (nb_le e w bit x) _ hm
  rw [hz, ← degree] at he
  have := twice (2*degree e w x) (sumI w)
  grind

theorem four_free (bit : ∀ i j, e i j ≤ 1) (sym : ∀ i j, e i j = e j i)
    (no4 : ∀ i j k l, 0 < e i j → 0 < e i k → 0 < e i l →
      0 < e j k → 0 < e j l → 0 < e k l → False) :
    3 * cost e w ≤ 2*(sumI w)^2 := by
  rcases max_support w (degree e w) with hz|⟨x,hx,hm⟩
  · simp [cost,hz,sumI_zero]
  have hf := triangle_free e (nb e w x) bit sym (by
    intro i j k hi hj hk
    have pos (a : Fin d) (p : 0 < nb e w x a) : 0 < e x a := by
      by_cases h : e x a = 0
      · simp [nb,h] at p
      omega
    exact no4 x i j k (pos i hi) (pos j hj) (pos k hk))
  have he := split e w (nb e w x) sym (nb_le e w bit x) _ hm
  rw [← degree] at he hf
  have := twice (3*degree e w x) (2*sumI w)
  grind

end Graph
end Ternary.Chart.Pine
