import Ternary.SereinSpreadEqual

/-! Exact kernel size without enumerating any labellings. -/
namespace Ternary.SereinSpread
open Cycle Lift
set_option maxHeartbeats 11370000
set_option maxRecDepth 11376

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
theorem kernel (q : Probe P) (a : ∀ b, ∃ v, P v=b) :
    N n*SereinCount.lost P=N d*N d := by
  have h := SereinSlice.kernel (columns d) (fun _ => 1)
    (fun v b => dot b (P v)) (fun _ => SereinWord.leftZero _)
    (fun _ _ _ => SereinWord.addLeft _ _ _) (divide q a)
  simp only [null,Nat.one_mul,total_const,columns_size] at h
  exact h

theorem size {Q : V (n+1) → G n} (q : Probe Q) (a : ∀ b, ∃ v, Q v=b) :
    SereinCount.lost Q=4*N n := by
  apply Nat.eq_of_mul_eq_mul_left (SereinBalance.pos n)
  rw [kernel q a]
  unfold N
  rw [Nat.pow_succ,show (4:Nat)=2*2 by decide]
  ac_rfl

end Ternary.SereinSpread
