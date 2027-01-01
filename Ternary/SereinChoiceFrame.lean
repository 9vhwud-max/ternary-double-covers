import Ternary.SereinChoiceTest

/-! A single isotropic frame for the entire family of lines. -/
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
theorem onto (i : Fin (n+1)) (x : Point n) (b : G n) :
    ∃ v, linesAt n i x v=b := by
  obtain ⟨u,e⟩ := SereinPair.onto x b
  exact ⟨SereinRemove.insert i u,by rw [linesAt,SereinRemove.back,e]⟩

theorem valid (n : Nat) : Valid (linesAt n) :=
  fun i x => ⟨probe i x,SereinSpread.size (probe i x) (onto i x)⟩

theorem frame (n : Nat) :
    ∃ W : G n → V (n+1), SereinOrth.Rows (n+1) W ∧ Frame W ∧
      SereinOrth.prod SereinBalance.gain n*((n+1)*3^n)≤
      SereinOrth.prod SereinBalance.room n*rating (linesAt n) W :=
  SereinOrth.construct (valid n)

end Ternary.SereinChoice
