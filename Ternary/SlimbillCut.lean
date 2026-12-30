import Ternary.AntvireoWidth

/-! An odd direction simultaneously supplies three pointed sections. -/
namespace Ternary.Slimbill
open Lower Chart
set_option maxHeartbeats 5640000
set_option maxRecDepth 5646

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch
open Blacktop
open Antvireo

theorem odd_axis (h : StarLit B) (z : C B 0=0) {i : Fin (d+1)}
    (u : Xi B i%2=1) (v : Fin 3) : 0<C (restrictList B i v) 0 := by
  have p (w) := point_even (letters h i w)
  have e (w) := one_cut B i w
  have f := Wren.empty_faces B i
  rw [sum3] at f
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  rcases (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v with rfl|rfl|rfl <;> omega

theorem pointed_cut (h : StarLit B) (z : C B 0=0) :
    ∃ i, ∀ v, 0<C (restrictList B i v) 0 := by
  obtain ⟨i,_,u⟩ := urgent h z
  exact ⟨i,odd_axis h z u⟩

end Ternary.Slimbill
