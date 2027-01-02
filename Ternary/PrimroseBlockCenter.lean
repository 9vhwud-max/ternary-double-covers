import Ternary.PrimroseTotalTotal

/-! Locate a doubled selection below twice the cube. -/
namespace Ternary.PrimroseBlock
open Cycle Lift
set_option maxHeartbeats 23410000
set_option maxRecDepth 23416

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
open PrimroseTotal
theorem center (h : Block 2 C X Y) (v : X.length+Y.length < 2*2^C.length) :
    Y.length=2^C.length ∧ Doubles Y (special C) := by
  have e : Y.length=2^C.length := Classical.byContradiction
    (fun f => Nat.not_le_of_gt v (outside h f))
  exact ⟨e,Classical.byContradiction (fun l => by have w := plain h e l; omega)⟩

end Ternary.PrimroseBlock
