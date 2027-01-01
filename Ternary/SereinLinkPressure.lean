import Ternary.SereinLinkClasses

/-! The symplectic obstruction to a uniform price on even grids. -/
namespace Ternary.SereinLink
open Cycle Lift
set_option maxHeartbeats 11470000
set_option maxRecDepth 11476

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
open SereinTable (rows)
open SereinDrop (projected)
open SereinOrth (prod)
open SereinBalance (gain room)
theorem pressure (n : Nat) :
    ∃ A : List (Box (n+1)), EvenAP A ∧ 0<marks A ∧ marks A≤2*3^(n+1) ∧
      prod gain n*((n+1)*marks A)≤prod room n*(6*lines A) ∧
      3145668*((n+1)*marks A)≤10000000*(6*lines A) := by
  obtain ⟨A,h,q,g⟩ := SereinCombo.light n
  have e : prod gain n*((n+1)*marks A)≤prod room n*(6*lines A) := by
    calc
      _ ≤ prod gain n*((n+1)*(2*3^(n+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q)
      _ = 6*(prod gain n*((n+1)*3^n)) := by
        rw [Nat.pow_succ,show 6=2*3 by decide]; ac_rfl
      _ ≤ 6*(prod room n*lines A) := Nat.mul_le_mul_left _ g
      _ = _ := by ac_rfl
  exact ⟨A,h,nonempty A h (SereinTrap.fraction g),q,e,SereinTrap.fraction e⟩

end Ternary.SereinLink
