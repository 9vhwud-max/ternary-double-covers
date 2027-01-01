import Ternary.SereinRemoveAdjoint

/-! The projection attached to a ternary line. -/
namespace Ternary.SereinChoice
open Cycle Lift
set_option maxHeartbeats 11390000
set_option maxRecDepth 11396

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
def linesAt (n : Nat) : Family n :=
  fun i x v => SereinPair.stripe x (SereinRemove.delete i v)

theorem probe (i : Fin (n+1)) (x : Point n) : Probe (linesAt n i x) := by
  refine ⟨?_,?_,?_⟩
  · have a : SereinRemove.delete i (base (n+1))=base n := by
      simp [SereinRemove.delete,base,SereinRemove.zero]
    rw [linesAt,a,SereinPair.zero]
  · intro v w
    have a : SereinRemove.delete i (plus v w)=
        plus (SereinRemove.delete i v) (SereinRemove.delete i w) := by
      simp [SereinRemove.delete,plus,SereinRemove.add]
    unfold linesAt
    rw [a,SereinPair.add]
  intro y h
  obtain ⟨z,a,b⟩ := SereinPair.partner x (SereinRemove.delete i y) h
  exact ⟨SereinRemove.insert i z,by rw [linesAt,SereinRemove.back,a],
    by rw [SereinRemove.dual,b]⟩

end Ternary.SereinChoice
