import Ternary.FrostwingOut

/-! At most four incoming units in width three, with no hypothesis on the other faces. -/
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

theorem flow_bit (D : Fan d) (m : Word Bool d) (i : Fin d) :
    fee D (other m i) i =
    (if D i ∧ axis m i = true then 1 else 0) +
      (if litD D m = 2 then 2 else 0) * (if D i ∧ axis m i = false then 1 else 0) := by
  by_cases hi : D i
  · have ht := lit_toggle hi m
    cases e : axis m i
    · have hq : litD D (other m i) = 3 ↔ litD D m = 2 := by
        rw [ht.1 e]
        omega
      simp [fee,hi,(toggle m i).1,e,hq]
    simp [fee,hi,(toggle m i).1,e]
  simp [fee,hi]

theorem in_three (hw : spanD D = 3) (m : Word Bool d) :
    sumI (fun i => fee D (other m i) i) ≤ 4 := by
  have hp := partition_bits D m
  simp only [flow_bit,sumI_add,sumI_mul]
  change litD D m + (if litD D m = 2 then 2 else 0) * bitsOff D m ≤ 4
  split <;> omega

theorem width_three (h : Covers L) (r : Point d) (hw : spanD D = 3) :
    2 * requests L r D ≤ 4 * supply L r D :=
  flip_budget _ _ (fee D) _ _ (fun m => out_three h r m hw) (in_three hw)

theorem paired (h : Covers L) (r : Point d) (D : Fan d) :
    requests L r D ≤ 2 * supply L r D := by
  by_cases hw : spanD D = 3
  · have := width_three h r hw
    omega
  exact away h r D hw

end Ternary.Frostwing
