import Ternary.NerineConverseIntegral

/-! Separate the two kinds of rows on synchronized columns. -/
namespace Ternary.NerineRail
open Cycle Lift
set_option maxHeartbeats 21120000
set_option maxRecDepth 21126

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
def Links (C : List (Col α)) (X Y : List α) :=
  (∀ c∈C, ∀ x∈X, c 0 x=c 1 x) ∧ (∀ c∈C, ∀ y∈Y, c 0 y≠c 1 y)

def Rail (k : Nat) (C : List (Col α)) (X Y : List α) :=
  Links C X Y ∧ Grid k C (X++Y)

theorem thinner (h : Links C X Y) (u : D ⊆ C) :
    Links D (X.filter p) (Y.filter p) :=
  ⟨fun e he _ hx => h.1 e (u he) _ (List.mem_filter.mp hx).1,
   fun e he _ hy => h.2 e (u he) _ (List.mem_filter.mp hy).1⟩

end Ternary.NerineRail
