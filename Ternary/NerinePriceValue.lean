import Ternary.NerinePriceWitness

/-! The integer marginal and the first-row count sum to the multiplicity. -/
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
theorem value (h : Rail k C X Y) (e : P.Sublist (special C)) :
    ∃ a b, bill Y P=2^C.length*b ∧ a+b=k ∧ ∃ R, a=(keep X R).length := by
  obtain ⟨R,v⟩ := witness e k
  have t := v X Y h
  have u : (keep X R).length≤k :=
    Nat.le_of_mul_le_mul_left (by rw [←t];omega) (Nat.pow_pos (by decide : 0<2))
  refine ⟨(keep X R).length,k-(keep X R).length,?_,by omega,R,rfl⟩
  rw [Nat.mul_sub]
  omega

end Ternary.NerinePrice
