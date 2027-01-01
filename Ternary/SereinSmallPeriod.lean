import Ternary.SereinSmallSwap

/-! A period detected by every surviving row combination. -/
namespace Ternary.SereinSmall
open Cycle Lift
set_option maxHeartbeats 11420000
set_option maxRecDepth 11426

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
theorem period (T : Data k d) (x : Point d) (b : G k)
    (h : projected T x b≠zeroG d) :
    ∃ z, dot b z=true ∧ Period (counts T x) z := by
  induction d with
  | zero => exact False.elim (h rfl)
  | succ d ih =>
    rw [count_step]
    by_cases a : dot b (SereinDrop.step T.1 x.1)=false
    · obtain ⟨z,c,e⟩ := ih T.2 x.2 (fun u => h ((SereinDrop.first T x b).trans
        (Prod.ext a u)))
      exact ⟨z,c,pass _ _ _ _ e⟩
    exact ⟨SereinDrop.step T.1 x.1,by
      cases p : dot b (SereinDrop.step T.1 x.1) <;> simp_all,swap _ _ _⟩

end Ternary.SereinSmall
