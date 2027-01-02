import Ternary.PrimroseReadGates

/-! Count surviving occurrences under those trit tests. -/
namespace Ternary.PrimroseRead
open Cycle Lift
set_option maxHeartbeats 23460000
set_option maxRecDepth 23466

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
theorem count (B : α → Box d) (X : List α) (x : Point d) :
    (keep X (gates B x)).length=tally (X.map B) x := by
  induction d generalizing X with
  | zero =>
    induction X with
    | nil => rfl
    | cons y X ih =>
      change X.length=(tally (X.map B) x) at ih
      change (y::X).length=tally ((y::X).map B) x
      simp [tally,hit] at ih ⊢
      omega
  | succ d ih =>
    rcases x with ⟨t,x⟩
    rw [open_head,NerineEvent.step,ih]
    exact (NemesiaWord.fixed (q:=fun a z => accepts (B z).1 a) (B:=B)
      (fun z _ a => faithful _ a) t x).symm

end Ternary.PrimroseRead
