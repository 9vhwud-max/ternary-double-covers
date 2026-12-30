import Ternary.KingrailDensity

/-! A single plan realizing all the invariants. -/
namespace Ternary.Snowbird
open Cycle Lift
set_option maxHeartbeats 6480000
set_option maxRecDepth 6486

open Maskedowl Stumpbill Queenbird Wrenlet Kingrail
variable {d h : Nat}

/-- Structural and quantitative conclusions are kept for one plan. -/
def Good (P : Pack d) (h : Nat) : Prop :=
  Valid P ∧ strict P h ∧ slope P h ∧ safe P h ∧ strong P h

theorem next_level {P : Pack d} (e : Good P h) :
    Good (node h (block h) P) (h+1) := by
  obtain ⟨v,b,s,k,j⟩ := e
  exact ⟨valid_node _ _ P v,strict_node b _,slope_node b s _,
         safe_node b s k _,at_node h v j⟩

theorem trees (h : Nat) : ∃ P : Pack (D h), Good P h := by
  induction h with
  | zero =>
    exact ⟨seed,valid_seed,Stumpbill.start.1,Stumpbill.start.2,safe_seed,
      Nat.le_refl 4⟩
  | succ h ih =>
    obtain ⟨P,e⟩ := ih
    exact ⟨node h (block h) P,next_level e⟩

theorem half {P : Pack d} (e : strong P h) :
    2^h*2^d ≤ 2*total P P.keys := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h+2 by omega)
  unfold strong at e
  calc
    _ = (h+2)*2^h*2^d := by rw [←Nat.mul_assoc]
    _ ≤ (h+4)*2^h*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := by rw [←Nat.mul_assoc, Nat.mul_comm (h+2) 2]; exact e

end Ternary.Snowbird
