import Ternary.DovekieOuter

/-! Four simultaneous prices for the exceptional probes. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

theorem wide_cost (e : Even A) (p : Wide A) (h : Covers A M T) :
    2^(d+1)+width A ≤ A.length+M.length+2 := by
  have a := outside e p h (some 0)
  have b := outside e p h (some 1)
  have c := outside e p h (some 2)
  have r := outside e p h none
  have z := Greenshank.four_cost A M
  rw [Nat.pow_succ]
  simp only [Greylag.four,width,num] at z ⊢
  omega

structure Bonds (A M : List (Box (d+1))) (T : Cut → Prop) : Prop where
  full : num T=0 → 2^(d+1)+live A≤A.length+M.length
  one : num T≤1 → 2^(d+1)≤A.length+M.length
  two : num T≤2 → 2^(d+1)≤A.length+M.length+1
  wide : 2^(d+1)+width A≤A.length+M.length+2

theorem zero_num (q : num T=0) (y : Cut) : ¬ T y := by
  simp only [num,Greylag.four] at q
  cases y with
  | none =>
    intro h
    rw [ite_eq_left h] at q
    omega
  | some v =>
    intro h
    rcases (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v with rfl|rfl|rfl <;>
      rw [ite_eq_left h] at q <;> omega

theorem start_full {A M : List (Box 1)} (p : Even A) (h : Covers A M T)
    (r : num T=0) : 2^1+live A≤A.length+M.length := by
  have g : Back A (A++M) [] 1 0 := by
    apply back_of_paid p
    rintro ⟨y,w⟩ _
    exact h y w (.inr (zero_num r _))
  have f := live_price p (small_clean A) g (by decide)
  have k := small A 0
  simp only [List.length_append,List.length_nil] at f
  omega

end Ternary.Dovekie
