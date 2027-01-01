import Ternary.LobeliaProfileOffset

/-! A uniform cap on the two parity profiles. -/
namespace Ternary.LobeliaProfile
open Cycle Lift
set_option maxHeartbeats 16870000
set_option maxRecDepth 16876

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
def tariff (r : Nat) := if r=0 then 85 else if r=2 then 84 else if r=3 then 35 else 0

def reserve (r m s : Nat) := tariff r*sqGap (tagLine r m s) 56

def spread (r m s n t : Nat) :=
  tariff r*sqGap (tagLine r m s) (tagLine r n t)

theorem reserve_cap (r m s : Nat) : reserve r m s ≤ 440640 := by
  have ht : tariff r≤85 := by unfold tariff; repeat' first | split | decide
  have he : ∀ x : Fin 129, sqGap x.val 56 ≤5184 := by decide +kernel
  exact Nat.mul_le_mul ht (he ⟨tagLine r m s, Nat.lt_succ_of_le (tag_cap ..)⟩)

theorem reserve_out (r m s : Nat) (h : m=0 ∨ 6<m) : reserve r m s=0 := by
  simp [reserve,outside _ _ _ h,sqGap]

end Ternary.LobeliaProfile
