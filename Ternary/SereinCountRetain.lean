import Ternary.SereinCountRows

/-! Projected dependence costs just the size of the kernel. -/
namespace Ternary.SereinCount
open Cycle Lift
set_option maxHeartbeats 11300000
set_option maxRecDepth 11306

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
open SereinDual (Hit)
def Keep (P : V d → G n) (U : G k → V d) (v : V d) :=
  Orth U v ∧ ¬Hit (fun b => P (U b)) (P v)

theorem eligible (h : Keep P U v) : Allowed U v := by
  refine ⟨h.1,?_⟩
  rintro ⟨b,e⟩
  exact h.2 ⟨b,congrArg P e⟩

noncomputable def kept (P : V d → G n) (U : G k → V d) :=
  total (columns d) (fun v => bit (Keep P U v))

noncomputable def lost (P : V d → G n) :=
  total (columns d) (fun v => bit (P v=zeroG n))

theorem price (q : Probe P) (t : Frame U) (g : Good P U) :
    N k*kept P U+N k*lost P=N d*N d := by
  rw [←Nat.mul_add,←SereinEntry.size t]
  apply congrArg (fun z => 2^k*z)
  unfold kept lost
  rw [←SereinDual.clash q t g,←total_plus]
  apply agree
  intro x
  by_cases h : Hit (fun b => P (U b)) (P x) <;> simp [Keep,h,bit]

end Ternary.SereinCount
