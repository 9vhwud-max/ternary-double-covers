import Ternary.PrimrosePartialPlain

/-! The noncentral alternatives cost at least twice the cube. -/
namespace Ternary.PrimroseTotal
open Cycle Lift
set_option maxHeartbeats 23400000
set_option maxRecDepth 23406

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
theorem outside (h : Block 2 C X Y) (e : Y.length≠2^C.length) :
    2*2^C.length≤X.length+Y.length := by
  obtain ⟨b,g,t⟩ := NerineTrace.counts h.1
  have w : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases w with rfl | rfl | rfl
  · rw [Nat.mul_zero] at t
    rw [OleariaCover.twice h t]
    omega
  · rw [Nat.mul_one] at t
    exact False.elim (e t)
  rw [Nat.mul_two] at t
  omega

end Ternary.PrimroseTotal
