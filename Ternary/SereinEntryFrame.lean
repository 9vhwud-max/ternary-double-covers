import Ternary.SereinSliceKernel

/-! Independent isotropic families and their orthogonality tests. -/
namespace Ternary.SereinEntry
open Cycle Lift
set_option maxHeartbeats 11270000
set_option maxRecDepth 11276

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
def Linear (U : G k → V d) :=
  U (zeroG k)=base d ∧ ∀ a b, U (op a b)=plus (U a) (U b)
def Free (U : G k → V d) := ∀ b, U b=base d → b=zeroG k
def Iso (U : G k → V d) := ∀ a b, form (U a) (U b)=false
def Orth (U : G k → V d) (v : V d) := SereinSlice.Vanish (fun b => form v (U b))
def Frame (U : G k → V d) := Linear U ∧ Free U ∧ Iso U

theorem inj (t : Frame U) : ∀ a b, U a=U b → a=b := by
  intro a b e
  apply SereinWord.cancel.mp
  apply t.2.1
  rw [t.1.2,e,SereinForm.addSelf]

theorem fixed (h : Iso U) (a : G k) : Orth U (U a) := h a

theorem same (h : Iso U) (v : V d) (b : G k) :
    Orth U (plus v (U b)) ↔ Orth U v := by
  unfold Iso at h
  simp [Orth,SereinSlice.Vanish,SereinForm.left,h]

end Ternary.SereinEntry
