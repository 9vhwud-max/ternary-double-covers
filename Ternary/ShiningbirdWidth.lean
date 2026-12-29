import Ternary.ShiningbirdTransfer

/-! Every width other than three admits a two-per-receiver budget. -/
namespace Ternary.Shiningbird
open Lower Chart
set_option maxHeartbeats 5040000
set_option maxRecDepth 5046

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser
open Myrtlefinch
open Owletnightjar

noncomputable def unitCost (D : Fan d) (_m : Word Bool d) (i : Fin d) :=
  if D i then 1 else 0

theorem nearest (h : Covers L) (r : Point d) (m : Word Bool d) (D : Fan d) :
    max 1 (spanD D - 2) * send L r m D ≤
    sumI (fun i => unitCost D m i * receive L r (other m i) D) := by
  by_cases e : send L r m D = 0
  · simp [e]
  rw [sending_one e,Nat.mul_one]
  obtain ⟨i,hi,ht⟩ := at_least_one h e
  have hv := sumI_ge (fun j => unitCost D m j * receive L r (other m j) D) i
  rw [unitCost,ite_eq_left hi,ht] at hv
  have hb : spanD D ≤ spanD (fun j => D j ∧ Clear L r m j) +
      sumI (fun j => unitCost D m j * receive L r (other m j) D) := by
    unfold spanD
    rw [← sumI_add]
    apply sumI_mono
    intro j
    by_cases hj : D j
    · by_cases hc : Clear L r m j
      · simp [hj,hc]
      simp [unitCost,hj,hc,reply e hj hc]
    simp [hj]
  have := few_clear h e
  omega

theorem width_price (h : Covers L) (r : Point d) (D : Fan d) :
    max 1 (spanD D - 2) * requests L r D ≤ spanD D * supply L r D :=
  flip_budget _ _ (unitCost D) _ _ (fun m => nearest h r m D) (fun _ => Nat.le_refl _)

theorem away (h : Covers L) (r : Point d) (D : Fan d) (hw : spanD D ≠ 3) :
    requests L r D ≤ 2 * supply L r D := by
  have ht := width_price h r D
  have e : spanD D ≤ max 1 (spanD D - 2) * 2 := by omega
  apply Nat.le_of_mul_le_mul_left (c:=max 1 (spanD D-2)) _ (by omega)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ e)

end Ternary.Shiningbird
