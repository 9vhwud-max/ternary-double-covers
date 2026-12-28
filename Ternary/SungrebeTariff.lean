import Ternary.SungrebeBudget

/-! The child prices with no remaining ordinary template. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

def tariff (l : Nat) := if l=4 then 4 else l-2

theorem cost_le (l : Nat) : tariff l ≤ l := by unfold tariff;split <;> omega

theorem due_empty (U : List (Sheet d)) : Enough 0 U (tariff U.length) := by
  refine ⟨fun hh => .inl ?_,?_,by omega⟩
  · simp [tariff,hh]
  intro hh; simp [tariff,hh]

theorem price_sum {a b c : Nat} (h : a+b+c≤4) :
    tariff a+tariff b+tariff c ≤4 := by
  have := cost_le a
  have := cost_le b
  have := cost_le c
  omega

theorem short_sum {a b c : Nat} (ha : a<4) (hb : b<4) (hc : c<4) (h : a+b+c≤4) :
    tariff a+tariff b+tariff c ≤1 := by
  simp only [tariff,show a≠4 by omega,show b≠4 by omega,show c≠4 by omega,ite_false]
  omega

theorem two_prices (f : Fin 3 → Nat) (h : ∀ i, f i≤4)
    (he : ∃ i, ∀ j, j≠i → f j<4) :
    tariff (f 0)+tariff (f 1)+tariff (f 2) ≤6 := by
  obtain ⟨i,hi⟩ := he
  have hp (j) : tariff (f j) ≤4 := Nat.le_trans (cost_le _) (h _)
  have hl (j) (hn : j≠i) : tariff (f j) ≤1 := by
    have := hi j hn
    unfold tariff
    split <;> omega
  rcases (by decide : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) i with rfl|rfl|rfl
  · have := hp 0
    have := hl 1 (by decide)
    have := hl 2 (by decide)
    omega
  · have := hp 1
    have := hl 0 (by decide)
    have := hl 2 (by decide)
    omega
  have := hp 2
  have := hl 0 (by decide)
  have := hl 1 (by decide)
  omega

end Ternary.Sungrebe
