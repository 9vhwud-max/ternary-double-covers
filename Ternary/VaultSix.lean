import Ternary.VaultPackPlane

/-! Four disjoint ordinary-grid accounts in dimension six. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical

theorem six216 {A : List (Box 6)} (h : Double A) (w : Five A) :
    fund (fun y => 18 < Junction.bill A y) (fun _ => 1) ≤ 216 := by
  have cap := mask_cap w (by decide)
  by_cases e : ∃ x, 18 < Junction.bill A x
  case neg =>
    have z (x) : ¬ 18 < Junction.bill A x := fun q => e ⟨x,q⟩
    simp [fund,z,census_const]
  obtain ⟨x,r⟩ := e
  have bits (i) : Purse.mask A i ≤ 1 := by unfold Purse.mask;split <;> omega
  have eq : HubBox.g A x = Purse.mask A := by
    funext i
    by_cases b : Gold A i x
    · simp [HubBox.g,b,(gold_mask cap r i).mp b]
    have n : Purse.mask A i ≠ 1 := mt (gold_mask cap r i).mpr b
    have := bits i
    simp [HubBox.g,b,show Purse.mask A i=0 by omega]
  have size : sumI (Purse.mask A) = 5 := by rw [←eq]; exact (Junction.large_full r).1
  have hole : ∃ i, Purse.mask A i = 0 := by
    apply Classical.byContradiction;intro no
    have f : Purse.mask A = fun _ => 1 := by
      funext j
      have n : Purse.mask A j ≠ 0 := fun q => no ⟨j,q⟩
      have := bits j;omega
    rw [f] at size;contradiction
  obtain ⟨i,b⟩ := hole
  have le (j) : Purse.mask A j + (if j=i then 1 else 0) ≤ 1 := by
    by_cases q : j=i
    · subst j;simp [b]
    simp [q,bits]
  have a : sumI (fun j => Purse.mask A j + (if j=i then 1 else 0)) = sumI (fun _ : Fin 6 => 1) := by
    rw [sumI_add,sumI_delta,size];rfl
  have single (j) (u : Purse.mask A j = 0) : j=i := by
    have t := full_sum le a j
    by_cases f : j=i
    · exact f
    simp [f,u] at t
  let P := fun (v : Cut) (y : Window 6) => axis y i = v
  have lim (v : Cut) : fund (ExpPart A (P v)) (fun _ => 1) ≤ 54 := by
    apply vault_high54 h w cap (P v) (fun _ => v)
    intro y q j u
    rw [single j u];exact q
  have split4 : fund (fun y => 18 < Junction.bill A y) (fun _ => 1) =
      fund (ExpPart A (P none)) (fun _ => 1) +
      fund (ExpPart A (P (some 0))) (fun _ => 1) +
      fund (ExpPart A (P (some 1))) (fun _ => 1) +
      fund (ExpPart A (P (some 2))) (fun _ => 1) := by
    unfold fund
    rw [←census_add,←census_add,←census_add]
    apply congrArg (census 1 1);funext y
    cases u : axis y i with
    | none => simp [ExpPart,P,u]
    | some k =>
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [ExpPart,P,u]
  rw [split4]
  have := lim none
  have := lim (some 0)
  have := lim (some 1)
  have := lim (some 2)
  omega

end Ternary.Vault
