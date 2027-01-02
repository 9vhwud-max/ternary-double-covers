import Ternary.NemesiaLengthPrice

/-! Any shorter cover requires at least two bits beyond its dimension. -/
namespace Ternary.NemesiaLength
open Cycle Lift
set_option maxHeartbeats 20840000
set_option maxRecDepth 20846

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint
open NemesiaMatch
open NemesiaRealize
open NemesiaBinary
open NemesiaCube
open NemesiaCopy
open NemesiaCopies
open NemesiaDimension

theorem obstruction {L : List (Box d)} (h : Double L) (e : Coded n L)
    (short : 2*L.length<3*2^d) : d+2≤n := by
  exact Nat.le_of_not_gt (fun z => Nat.not_lt_of_ge (price h e (by omega)) short)

theorem threshold {L : List (Box d)} (h : Double L) (e : Coded n L)
    (short : L.length≤2^d) : d+2≤n := by
  have p : 0<2^d := Nat.pow_pos (by decide)
  exact obstruction h e (by omega)

end Ternary.NemesiaLength
