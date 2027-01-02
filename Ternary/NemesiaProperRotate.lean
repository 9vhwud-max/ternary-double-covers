import Ternary.NemesiaProperNonconstant

/-! Bring an arbitrary column first without changing any count or admissibility. -/
namespace Ternary.NemesiaProper
open Cycle Lift
set_option maxHeartbeats 20500000
set_option maxRecDepth 20506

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

theorem rotate (hq : q∈Q) : ∃ R, Q.Perm (q::R) := by
  classical
  exact ⟨_,List.perm_cons_erase hq⟩

end Ternary.NemesiaProper
