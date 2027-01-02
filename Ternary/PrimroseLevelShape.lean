import Ternary.PrimroseLevelLast

/-! Equality forces exactly one exceptional status. -/
namespace Ternary.PrimroseLevel
open Cycle Lift
set_option maxHeartbeats 23450000
set_option maxRecDepth 23456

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
open PrimroseBlock
open PrimroseCover
open PrimroseGap
open PrimroseActual
theorem shape (h : Double (U++V)) (e : Synced U V)
    (l : V.length=2^d → Delayed (2^d) 1 d V (readout d))
    (v : (U++V).length < 2*2^d) :
    (U++V).length+1=2*2^d ∧ V.length=2^d ∧
    bill V (readout d)=2*2^d ∧ NerineSupport.Strict V (readout d) := by
  obtain ⟨b,p,R,t,_,_,z,_⟩ := inverse h e v
  have f := last h e l
  have g := l b _ t (by rw [Nat.one_mul,z])
  have y : (readout d).length=d := by
    rw [readout,NerineWide.length,columns,NerineTransfer.table_size]
  have a : p::R=readout d := t.eq_of_length (Nat.le_antisymm t.length_le (by omega))
  rw [a] at z
  refine ⟨by omega,b,z,?_⟩
  have w := PrimroseGuard.safe (k:=d) (rail h e)
  unfold columns at w
  rw [NerineTransfer.table_size] at w
  exact PeonyGate.strict (by rw [y];exact w b (l b)) (by rw [b,z])

end Ternary.PrimroseLevel
