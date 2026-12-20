import Ternary.PartnerRow
import Ternary.FootJoint

/-! Every trial with at least 86 positive points needs nine boxes.
We use no assumptions on multiplicities away from the trial mask. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode Partner
variable {B : List (Box 5)} {J : Window 5 → Nat}

theorem score_lower (t : Trial B J) :
    6*subtotal J (emptyAt B) ≤ total B (Partner.score B J) := by
  have each (x) : J x * emptyAt B x ≤ sumI (fun i => beacon B J i x) := by
    by_cases k : J x = 0
    · simp [k]
    obtain ⟨i,h⟩ := t.triangles x (by have := t.binary x; omega)
    exact Nat.le_trans (by simp [beacon,h]) (sumI_ge (fun i => beacon B J i x) i)
  let F (i : Fin 5) (x : Window 5) := total B (fun b => Partner.mark B J b i x)
  have line (i) (x) : 6*allAt i (beacon B J i) x ≤ allAt i (F i) x := by
    by_cases e : Triangle B J x i
    · have eq (v) : count B (put x i v) + 2*beacon B J i (put x i v) = 2 ∧
          F i (put x i v) = count B (put x i v) := by
        have k := e.1 v
        refine ⟨?_,by simp [F,Partner.mark,triangle_line,e,count]⟩
        rcases t.mass _ k with z|z <;> simp [beacon,triangle_line,e,k,emptyAt,z]
      have := eq none; have := eq (some 0); have := eq (some 1); have := eq (some 2)
      have q := e.2
      simp only [allAt,sum4,sum3] at q ⊢
      omega
    have z (v) : beacon B J i (put x i v) = 0 := by simp [beacon,triangle_line,e]
    simp [allAt,sum4,sum3,z]
  have axes (i) : 6*census 1 1 (beacon B J i) ≤ census 1 1 (F i) := by
    have a := census_mono 1 1 (line i)
    rw [census_mul,average,average] at a
    omega
  have u := sumI_mono axes
  have p := census_mono 1 1 each
  rw [sumI_mul,←exchange F] at u
  rw [census_sumI 1 1 (beacon B J)] at p
  unfold Partner.score
  rw [←distributed B (Partner.mark B J)]
  exact Nat.le_trans (Nat.mul_le_mul_left 6 p) u

theorem eight_cap (t : Trial B J) (lim : B.length ≤ 8) : subtotal J (occupied B) ≤ 83 := by
  have q := total_le B _ _ (row t lim)
  rw [total_scale,total_plus,total_scale,total_const,sum_area,t.totals.1] at q
  have a := score_lower t
  have := t.totals.2.1
  omega

theorem nine (t : Trial B J) (lo : 86 ≤ subtotal J (occupied B)) : 9 ≤ B.length := by
  apply Nat.le_of_not_lt; intro h
  have := eight_cap t (by omega)
  omega

end Ternary.Active.Refine.Foot
