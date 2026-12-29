import Ternary.ShiningbirdWidth

/-! Give two units to a sending all-ones corner, one to each flipped zero otherwise. -/
namespace Ternary.Frostwing
open Lower Chart
set_option maxHeartbeats 5050000
set_option maxRecDepth 5056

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
open Shiningbird

noncomputable def bitsOff (D : Fan d) (m : Word Bool d) :=
  sumI (fun i => if D i ∧ axis m i = false then 1 else 0)

theorem partition_bits (D : Fan d) (m : Word Bool d) :
    litD D m + bitsOff D m = spanD D := by
  unfold litD bitsOff spanD
  rw [← sumI_add]
  apply congrArg (@sumI d)
  funext i
  by_cases h : D i <;> cases e : axis m i <;> simp [h]

noncomputable def fee (D : Fan d) (m : Word Bool d) (i : Fin d) :=
  if D i then if axis m i = false then 1 else if litD D m = 3 then 2 else 0 else 0

theorem out_three (h : Covers L) (r : Point d) (m : Word Bool d) (hw : spanD D = 3) :
    2 * send L r m D ≤ sumI (fun i => fee D m i * receive L r (other m i) D) := by
  by_cases hf : send L r m D = 0
  · simp [hf]
  rw [sending_one hf,Nat.mul_one]
  have hp := partition_bits D m
  by_cases ht : litD D m = 3
  · obtain ⟨i,hi,hh⟩ := at_least_one h hf
    have hs : axis m i ≠ false := by
      intro he
      have hz := sumI_ge (fun j => if D j ∧ axis m j = false then 1 else 0) i
      rw [ite_eq_left ⟨hi,he⟩] at hz
      unfold bitsOff at hp
      omega
    have hz := sumI_ge (fun j => fee D m j * receive L r (other m j) D) i
    simpa [fee,hi,hs,hh,ht] using hz
  have hk := (sender_size hf).2
  apply Nat.le_trans (show 2 ≤ bitsOff D m by omega)
  apply sumI_mono
  intro i
  split
  · next h0 => simp [fee,h0.1,h0.2,false_reply h hf h0.1 h0.2]
  · exact Nat.zero_le _

end Ternary.Frostwing
