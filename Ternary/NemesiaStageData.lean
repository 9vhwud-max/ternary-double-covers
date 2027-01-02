import Ternary.NemesiaHalvesTriad

/-! Keep the ambient parameter list separate from the used sublist. -/
namespace Ternary.NemesiaStage
open Cycle Lift
set_option maxHeartbeats 20570000
set_option maxRecDepth 20576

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
open NemesiaRestrict
open NemesiaHalves

structure Model (k : Nat) (X Y : List α) (D : Move α) (Q : List (Col α)) : Prop where
  pos : 0<k
  sub : Y.Sublist X
  grid : Grid k Q Y
  good : Proper Q Y
  space : Space X D
  aff : Aff X D Q

theorem perm_model (h : Model k X Y D Q) (e : Q.Perm R) : Model k X Y D R :=
  ⟨h.pos,h.sub,perm_columns e h.grid,perm_good h.good e,h.space,perm_aff h.aff e⟩

end Ternary.NemesiaStage
