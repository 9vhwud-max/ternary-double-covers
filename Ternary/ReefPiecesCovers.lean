import Ternary.ReefPiecesPrice

/-! A mixed cover at each height with explicit branching and density prices. -/
namespace Ternary.ReefPieces
open Cycle Lift
set_option maxHeartbeats 9900000
set_option maxRecDepth 9906

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
open ReefLabels (plan)
variable {L : Nat}
open ReefNumber (Yield)
theorem cover (B : Portal k F A) (p : 2≤A) (q : k=2*A) (s : F≤k)
    (h : Nat) : Yield (A^h) (price B h) (tree B h).board.d := by
  obtain ⟨c⟩ := ReefPair.colors B (GroveBulk.positive B) s h
  have m : Nonempty (Coloring (tree B h) (A^h*price B h)) := by
    rw [←factor B q h]
    exact ⟨c⟩
  obtain ⟨l⟩ := m
  exact ReefNumber.priced l (Nat.pow_pos (by omega)) (positive B h) (BraidHold.mean B h)

theorem feasible (B : Portal k F A) (p : 2≤A) (q : k=2*A) (s : F≤k)
    (h : Nat) : ∃ d, d+B.board.d≤B.board.d*k^h ∧ Yield (A^h) (price B h) d :=
  ⟨_,BraidHold.width B (by omega) h,cover B p q s h⟩

end Ternary.ReefPieces
