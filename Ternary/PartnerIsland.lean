import Ternary.MixedFiberTransport
import Ternary.PartnerClosure

/-! Excluding the specified lifting of the trimmed Mixed mask. The
negative budget is required of the ambient island, not of its submask. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {a : Window d} {i : Fin d}

theorem noSubmask (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5)
    (T : Window d → Nat) (sub : ∀ x, T x ≤ K x)
    (hB : count (q.project T L) = count B)
    (preserves : ∀ x, mask P x = 1 → T (q.lift x) = 1) : ¬PartnerLate.Budget L K 11 := by
  have fix : Fixed (component L i) a T := fun x n => S.fixed x
    (fun z => n (Nat.eq_zero_of_le_zero (Nat.le_trans (sub x) (Nat.le_of_eq z))))
  have A : Agrees (fun x => count L (q.lift x)) := by
    intro x hx
    rw [←hB]
    exact (q.mass fix L x (preserves x hx)).symm
  have D : Residual (fun x => count L (q.lift x)) := by
    unfold Residual
    rw [←hB]
    exact extraD q fix L
  have Psub (x) (hx : mask P x = 1) : K (q.lift x) = 1 := by
    have := sub (q.lift x)
    have := S.binary (q.lift x)
    have := preserves x hx
    omega
  exact noLiftOfData h S cap q (forcedU h S cap q A D Psub) (agreement A D) D

theorem noTrimmed (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5)
    (T : Window d → Nat) (sub : ∀ x, T x ≤ K x)
    (hB : count (q.project T L) = count B)
    (hE : ∀ x, T (q.lift x) = mask E x) : ¬PartnerLate.Budget L K 11 := by
  apply noSubmask h S cap q T sub hB
  intro x p
  have := (nesting x).1
  have := sub (q.lift x)
  have := S.binary (q.lift x)
  have := hE x
  omega

end Ternary.Active.Refine.Foot.Mixed
