import Ternary.MurreBars

/-! One coordinate, including any prescribed exceptional vertex. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

abbrev Row (f : Point (d+1) → Nat) (v : Fin 3) : Point d → Nat :=
  fun x => f (v,x)

theorem split_weight (f : Point (d+1) → Nat) :
    weight f = size3 (fun v => weight (Row f v)) := by
  rw [weight,grid,words_step]
  simp only [total_cons,total_nil,Nat.add_zero]
  exact (Nat.add_assoc _ _ _).symm

def ask (a : Nat) (i j : Fin 3) := a * (Side.one i).hit j

theorem ask_sum (a : Nat) (i : Fin 3) : size3 (ask a i) = a := by
  have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases t with rfl|rfl|rfl <;> simp [size3,ask,Side.hit]

theorem ask_le (a : Nat) (i j : Fin 3) : ask a i j ≤ a := by
  by_cases h : j = i <;> simp [ask,Side.hit,h]

theorem balance_base (b : Fin 3 → Nat) (i : Fin 3) (v : ∀ j, b j = 1 ∨ b j = 2) :
    Balance (fun j => b j - ask (size3 b % 2) i j) := by
  have u := v 0
  have t := v 1
  have w := v 2
  have a := ask_sum (size3 b % 2) i
  simp only [Balance,size3] at a ⊢
  constructor
  · omega
  · intro j
    have g : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases g with rfl|rfl|rfl <;> omega

theorem start (f : Point 1 → Nat) (v : Valid f) : OpenAt f := by
  intro p
  let b (j : Fin 3) := f (j,())
  have e : weight f = size3 b := by
    rw [split_weight]
    rfl
  let r j := b j - ask (size3 b % 2) p.1 j
  have h : Balance r := balance_base b p.1 (fun j => v (j,()))
  refine ⟨bars (d := 0) () r,bar_dim _ _,fun x => ?_⟩
  erw [bar_load (d := 0) () r h x,e]
  change r x.1 * 1 + size3 b % 2 * ((Side.one p.1).hit x.1 * 1) = b x.1
  have y : ask (size3 b % 2) p.1 x.1 ≤ b x.1 := by
    have := ask_le (size3 b % 2) p.1 x.1
    have t : b x.1 = 1 ∨ b x.1 = 2 := v x
    omega
  rw [Nat.mul_one,Nat.mul_one]
  exact Nat.sub_add_cancel y

end Ternary.Murre
