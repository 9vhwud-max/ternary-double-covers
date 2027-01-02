import Ternary.NerineJoinTake

/-! Every sublist of third answers has a complementary first-row cell. -/
namespace Ternary.NerinePrice
open Cycle Lift
set_option maxHeartbeats 21160000
set_option maxRecDepth 21166

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
open NerineJoin
theorem witness (e : P.Sublist (special C)) (k : Nat) :
    ∃ R, LinkBill k C P R := by
  induction C generalizing P with
  | nil =>
    have t := e.eq_of_length (Nat.le_antisymm e.length_le (Nat.zero_le _))
    change P=[] at t
    subst P
    refine ⟨[],?_⟩
    intro X Y h
    have v := h.2
    change (X++Y).length=k at v
    rw [List.length_append] at v
    simp [zero,keep,←v,Nat.add_comm]
  | cons c C ih =>
    rw [NerineWide.cons] at e
    rcases List.sublist_cons_iff.mp e with s | ⟨Q,rfl,s⟩
    · obtain ⟨R,v⟩ := ih s
      exact ⟨_,NerineJoin.skip v c⟩
    obtain ⟨R,v⟩ := ih s
    exact ⟨_,NerineJoin.take v c⟩

end Ternary.NerinePrice
