import Ternary.NemesiaTestBalanced

/-! Every inhabited affine fibre has at least half the parameters. -/
namespace Ternary.NemesiaRestrict
open Cycle Lift
set_option maxHeartbeats 20550000
set_option maxRecDepth 20556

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
open NemesiaShift
open NemesiaTest

theorem at_least (v : Space X D) (h : Bit X D f) (hz : z∈X) (e : f z=true) :
    X.length ≤ 2*(X.filter f).length := by
  by_cases b : ∃ y ∈ X, f y=false
  · exact Nat.le_of_eq (balanced v h ⟨⟨z,hz,e⟩,b⟩).symm
  have t : X.filter f=X := List.filter_eq_self.mpr (by
    intro a ha
    cases q : f a
    · exact False.elim (b ⟨a,ha,q⟩)
    · rfl)
  rw [t]
  omega

end Ternary.NemesiaRestrict
