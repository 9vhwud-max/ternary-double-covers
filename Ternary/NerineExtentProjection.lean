import Ternary.NerineTraceCentred

/-! A nonempty third-letter intersection has power-of-two density. -/
namespace Ternary.NerineExtent
open Cycle Lift
set_option maxHeartbeats 21180000
set_option maxRecDepth 21186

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
open NerinePrice
open NerineTrace
theorem quantized (h : Rail k C X Y) (u : Y.length=2^C.length)
    (e : P.Sublist (special C)) (a : x∈keep Y P) :
    ∃ j≤P.length, 2^j≤k ∧ bill Y P=2^C.length*2^j := by
  obtain ⟨j,t,z⟩ := NerineConverse.power (even (NerineSift.sub (centred h u) e)) a
  obtain ⟨c,b,w,g,_⟩ := value h e
  rw [u,Nat.mul_comm _ (2^C.length)] at z
  have l := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) (z.symm.trans w)
  exact ⟨j,t,by omega,z⟩

end Ternary.NerineExtent
