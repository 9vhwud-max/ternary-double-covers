import Ternary.ReefPairColor

/-! Simultaneous control of palette size, mean output count, and dimension. -/
namespace Ternary.ReefPair
open Cycle Lift
set_option maxHeartbeats 9860000
set_option maxRecDepth 9866

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (goes Meter)
open BraidCover (Cert)
open ReefLocal (shade)
open BraidKeys (Mean)
variable {M G : Nat}
theorem colors (B : Portal k F A) (u : 0<F) (q : F≤k) (h : Nat) :
    Nonempty (Coloring (tree B h) (B.board.keys.length*(k*F)^h)) := by
  obtain ⟨S,s⟩ := ReefMove.heights B q h
  exact ⟨paint s (Nat.lt_of_lt_of_le u q) u (GroveRule.nonempty _)⟩

theorem packed (B : Portal k F A) (p : 2≤k) (q : F≤k) (h : Nat) :
    ∃ X : Family, X.board.d+B.board.d≤B.board.d*k^h ∧ Mean (A^h) X.rows ∧
      Nonempty (Coloring X (B.board.keys.length*(k*F)^h)) :=
  ⟨tree B h,BraidHold.width B p h,BraidHold.mean B h,
    colors B (GroveBulk.positive B) q h⟩

end Ternary.ReefPair
