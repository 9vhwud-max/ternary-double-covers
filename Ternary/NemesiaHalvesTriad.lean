import Ternary.NemesiaHalvesQuarter

/-! Three constant readings form a two-equation event. -/
namespace Ternary.NemesiaHalves
open Cycle Lift
set_option maxHeartbeats 20560000
set_option maxRecDepth 20566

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

def constantAt (q : Col α) (z : α) :=
  (!(q 0 z ^^ q 1 z)) && (!(q 0 z ^^ q 2 z))

theorem flat_mass (v : Space X D) (a : Aff X D (q::Q)) (hz : z∈X)
    (e : constantAt q z=true) :
    X.length ≤ 4*(X.filter (constantAt q)).length := by
  obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp e
  exact quarter v (agrees (is_bit a 0) (is_bit a 1))
    (agrees (is_bit a 0) (is_bit a 2)) hz u w

end Ternary.NemesiaHalves
