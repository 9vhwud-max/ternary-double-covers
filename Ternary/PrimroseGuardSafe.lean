import Ternary.PrimroseTightTotal

/-! Read the power bound hypotheses from a synchronized section. -/
namespace Ternary.PrimroseGuard
open Cycle Lift
set_option maxHeartbeats 23370000
set_option maxRecDepth 23376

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
theorem safe (h : Rail 2 C X Y) (e : Y.length=2^C.length)
    (l : Delayed (2^C.length) 1 k Y (special C)) :
    Safe Y (special C) k := by
  refine ⟨by rw [e];exact Nat.pow_pos (by decide),NerineTrace.centred h e,?_,?_⟩
  · intro P s
    have z := OleariaClasses.classes h s
    omega
  intro P s w
  apply l P s
  rw [Nat.one_mul,w,e]

end Ternary.PrimroseGuard
