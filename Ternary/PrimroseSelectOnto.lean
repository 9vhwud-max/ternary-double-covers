import Ternary.PrimroseSelectSublist

/-! Realize each selection with just two trits. -/
namespace Ternary.PrimroseSelect
open Cycle Lift
set_option maxHeartbeats 23480000
set_option maxRecDepth 23486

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
theorem onto (B : α → Box d) (e : P.Sublist (special (table B))) :
    ∃ x, pick B x=P := by
  induction d generalizing P with
  | zero =>
    have z := e.length_le
    change P.length≤0 at z
    exact ⟨(),(List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero z)).symm⟩
  | succ d ih =>
    rw [table,NerineWide.cons] at e
    rcases List.sublist_cons_iff.mp e with a | ⟨Q,rfl,a⟩
    · obtain ⟨x,rfl⟩ := ih _ a
      exact ⟨(0,x),rfl⟩
    obtain ⟨x,rfl⟩ := ih _ a
    exact ⟨(2,x),rfl⟩

end Ternary.PrimroseSelect
