import Ternary.PrimroseDepthWitness

/-! Characterize delay by ordinary point covering. -/
namespace Ternary.PrimroseHole
open Cycle Lift
set_option maxHeartbeats 23540000
set_option maxRecDepth 23546

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimroseCover PrimroseGap PrimroseLevel PrimroseHalf PrimroseGuard
open NerineTransfer NerineJoin
variable {B : α → Box d} {c : Col α} {t : Fin 3}
open PrimroseRead
open PrimroseIndex
open PrimroseSelect
open PrimroseTrace
open PrimroseSkip
open PrimrosePoint
open PrimroseEquate
open PrimroseDepth
theorem criterion (h : Double (U++V)) (e : Synced U V) :
    Delayed (2^d) 1 k V (readout d) ↔ ∀ x, depth x<k → 0<tally U x := by
  constructor
  · intro v x z
    exact Nat.pos_of_ne_zero (fun t => Nat.not_le_of_gt z (missed h e v x t))
  intro v L t a
  rw [Nat.one_mul] at a
  obtain ⟨x,_,j,f⟩ := site h e t a
  apply Nat.le_of_not_gt
  intro b
  exact Nat.ne_of_gt (v x (by omega)) f

end Ternary.PrimroseHole
