import Ternary.HyacinthShellBoundary

/-! An identity valid separately on every occurrence. -/
namespace Ternary.HyacinthShell
open Cycle Lift
set_option maxHeartbeats 18290000
set_option maxRecDepth 18296

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
theorem each (p : Scale q m) (h : H+1≤m) (d : Nat) :
    (H+1)*(H+2)*credit q (H+1) d + q*debit H d =
    (H+1)*(H+2)*credit q H d + q*debit (H+1) d := by
  by_cases u : d=H+1
  · subst d
    obtain ⟨b,c,e,f⟩ := jump q H
    rw [b,c,e,f,boundary p h]
    simp
  · obtain ⟨b,c⟩ := stationary q u
    rw [b,c]

end Ternary.HyacinthShell
