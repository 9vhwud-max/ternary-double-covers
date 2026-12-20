import Ternary.MixedFiberProfile
import Ternary.PartnerLate

/-! A suffix obstruction for a lift of this particular full mask.
All transport assumptions are explicit; a trial is not itself a lift. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
attribute [local instance] eachCut

def ordinary (x : Window 5) : Nat :=
  if count B x = 0 ∧ ∃ i, allAt i (count B) x = 6 ∧ axis x i ≠ none then 1 else 0

set_option maxHeartbeats 2000000 in
theorem ordinary_count : census 1 1 ordinary = 18 := by
  have ef : ordinary =
      fun x => if fast x = 0 ∧ ∃ i, flag i x = 1 ∧ axis x i ≠ none then 1 else 0 := by
    funext x
    simp only [ordinary,flag_eq,count_eq]
    simp
  rw [ef]
  decide +kernel

theorem ordinary_selected (x : Window 5) (e : ordinary x = 1) :
    mask U x = 1 ∧ count B x = 0 := by
  unfold ordinary at e
  split at e
  next h =>
    obtain ⟨z,i,s,_⟩ := h
    exact ⟨member x i s,z⟩
  contradiction

private theorem mask0 {Q : Window 5 → Bool} {x : Window 5} (h : mask Q x ≠ 1) : mask Q x = 0 := by
  unfold mask at h ⊢; cases he : Q x <;> simp [he] at *

variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

theorem noBudget (h : Double L) (lift : Window 5 → Window d)
    (hInt : ∀ f, subtotal K f = subtotal (mask U) (fun x => f (lift x)))
    (hCnt : ∀ x, mask U x = 1 → count L (lift x) = count B x)
    (hOrd : ∀ x, ordinary x = 1 → ∃ i, selected L (rank L) i (lift x) ∧
      many L (rank L) i (lift x) = 1 ∧ axis (lift x) i ≠ none)
    (hPos : ∀ x, mask P x = 1 → 2 ≤ crowd L (lift x)) : ¬ PartnerLate.Budget L K 11 := by
  have size : census 1 1 K = 492 := by
    have a := hInt (fun _ => 1)
    simp only [subtotal,Nat.mul_one] at a
    exact a.trans totals.2.1
  have mass : subtotal K (count L) = 480 := by
    rw [hInt,←massU]
    apply congrArg (census 1 1)
    funext x
    by_cases hz : mask U x = 1
    · simp [hCnt x hz]
    have : mask U x = 0 := mask0 hz
    simp [this]
  have z : 18 ≤ subtotal K (fun x => emptyAt L x * late L x) := by
    rw [←ordinary_count,hInt]
    apply census_mono
    intro x
    by_cases e : ordinary x = 1
    · obtain ⟨u,a⟩ := ordinary_selected x e
      obtain ⟨i,b,c,f⟩ := hOrd x e
      have st := (hCnt x u).trans a
      have := PartnerLate.ordinary h st b c f
      simp [emptyAt,e,u,st,this]
    have : ordinary x = 0 := by unfold ordinary at e ⊢; split at e <;> simp_all
    simp [this]
  have p : subtotal K (fun x => occupied L x * late L x) = 0 := by
    rw [hInt]
    have e (x : Window 5) : mask U x * (occupied L (lift x) * late L (lift x)) = 0 := by
      by_cases u : mask U x = 1
      · by_cases v : mask P x = 1
        · have k := late_single L (lift x)
          have b := hPos x v
          have le : ¬ crowd L (lift x) ≤ 1 := by omega
          simp [Refine.single,le] at k
          simp [k]
        have hp : mask P x = 0 := mask0 v
        have a := hCnt x u
        rw [count_eq,fast,hp] at a
        simp [occupied,a]
      have : mask U x = 0 := mask0 u
      simp [this]
    simp only [subtotal,e,census_const,Nat.zero_mul]
  unfold PartnerLate.Budget
  omega

end Ternary.Active.Refine.Foot.Mixed
