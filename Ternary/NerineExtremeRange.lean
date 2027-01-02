import Ternary.NerineFirstHead

/-! An integral first failure takes one of two extreme values. -/
namespace Ternary.NerineExtreme
open Cycle Lift
set_option maxHeartbeats 20970000
set_option maxRecDepth 20976

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
def Extreme (X : List α) (P : List (α → Bool)) (b : Bool) :=
  bill X P = if b then 2*X.length else 0

theorem range (h : Fault X (p::P)) (g : Integral X (p::P)) :
    ∃ b, Extreme X (p::P) b := by
  have t := halves X p P
  rw [trailing h.1 _ (.refl _)] at t
  obtain ⟨v,w⟩ := g _ (.refl _)
  have j := h.2
  rcases Nat.lt_or_ge v 2 with a | a
  · have b : v=0 ∨ v=1 := by omega
    rcases b with rfl | rfl
    · exact ⟨false,by change bill X (p::P)=0;simpa using w⟩
    exact False.elim (j (by simpa only [Nat.mul_one] using w))
  · have b := Nat.mul_le_mul_left X.length a
    exact ⟨true,by change bill X (p::P)=2*X.length;omega⟩

end Ternary.NerineExtreme
