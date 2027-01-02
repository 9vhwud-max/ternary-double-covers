import Ternary.NemesiaShiftTransport

/-! Restrict the translation law to a fibre of one affine test. -/
namespace Ternary.NemesiaShift
open Cycle Lift
set_option maxHeartbeats 20530000
set_option maxRecDepth 20536

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue
open NemesiaDelete
open NemesiaProper
open NemesiaChange
variable {D : Move α}
open NemesiaLayer

theorem fibre (v : Space X D) (h : Bit X D f) : Space (X.filter f) D := by
  intro a ha b hb
  obtain ⟨ha,u⟩ := List.mem_filter.mp ha
  obtain ⟨hb,w⟩ := List.mem_filter.mp hb
  have g := (v a ha b hb).filter f
  have e (z : α) (hz : z∈X) : (f ∘ D a b) z=f z := by
    simp [Function.comp,h a ha b hb z hz,u,w]
  rw [List.filter_map,List.filter_congr e] at g
  exact g

end Ternary.NemesiaShift
