import Ternary.QuailStrict

/-! A conditional row cannot contribute a single occurrence on a point-free cut. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

theorem row_large (h : Double L) (D : Distinct i j k)
    (z : points L i k v w = 0) (odd : row L i k j v w % 2 = 1) :
    3 ≤ row L i k j v w := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨a,ha⟩ := keep i j D.1
    obtain ⟨c,hc⟩ := keep i k D.2.1
    have ac : a ≠ c := by
      intro e; subst c
      obtain ⟨x,hx⟩ := realize (fun l => if l=j then .one 0 else .omitOne 0)
      have p := (ha x).symm.trans (hc x)
      simp [hx,D.2.2.symm] at p
    cases d with
    | zero => exact Fin.elim0 a
    | succ d =>
      obtain ⟨r,hr⟩ := keep c a ac.symm
      let A := restrictList (restrictList L i v) c w
      have q : C A 0 = points L i k v w := by
        unfold A C points; rw [restrict_total,restrict_total]
        apply congrArg (total L); funext x
        unfold wide touch
        rw [pairs_shrink x i, pairs_shrink (shrink x i) c,hc]; grind
      have t : Xi A r = row L i k j v w := by
        unfold Xi A row; rw [restrict_total,restrict_total]
        apply congrArg (total L); funext x
        rw [ite_eq_right (show ¬(j=i ∨ j=k) from fun e => e.elim D.1.symm D.2.2)]
        unfold wide touch
        rw [pairs_shrink x i,pairs_shrink (shrink x i) c,hc,hr,ha]; grind
      have g := Xi_no_one (restrict_double (restrict_double h i v) c w) (q.trans z) r
      rw [t] at g; omega

theorem row_marginal (L : List (Box d)) (D : Distinct i j k) (v : Z) :
    sum3 (row L i k j v) % 2 = Y L i j v % 2 := by
  unfold row Y
  rw [sum3tot]
  simp only [D.1,ite_false,ite_eq_right (show ¬(j=i ∨ j=k) from fun e => e.elim D.1.symm D.2.2)]
  have add (F G : Box d → Nat) (r : ∀ x, F x % 2 = G x % 2) :
      total L F % 2 = total L G % 2 := by
    induction L with
    | nil => rfl
    | cons x xs ih => rw [total_cons,total_cons]; have := r x; omega
  apply add; intro x
  change sum3 (fun w => if pairs x = wide x i + wide x k + 1 then
    touch x i v * touch x k w * wide x j else 0) % 2 =
    (if pairs x = wide x i + 1 then touch x i v * wide x j else 0) % 2
  have p : sum3 (fun w => touch x i v * touch x k w * wide x j) =
      touch x i v * (1+wide x k) * wide x j := by
    simp only [sum3,← Nat.add_mul,← Nat.mul_add,touch,wide,side_mass]
  by_cases e : pairs x = wide x i + wide x k + 1
  · simp only [e,ite_true,p]
    rcases wide_bit x k with t|t <;> rw [t] <;> simp <;> grind
  · simp only [e,ite_false]; unfold sum3
    split
    · have := wide_bit x k
      have : wide x j = 0 := by have := wide3 x D.1 D.2.1 D.2.2; omega
      rw [this,Nat.mul_zero]; rfl
    · rfl

end Ternary.Wagtail
