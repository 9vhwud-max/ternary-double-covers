import Ternary.Lift

/-! Ternary point updates and the pair box with prescribed omitted letters. -/
namespace Ternary.TraceLine
open Cycle Lift
set_option maxHeartbeats 10130000
set_option maxRecDepth 10136

abbrev Pt (n : Nat) := Fin n → Fin 3
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
def set (x : Pt n) (t : Fin n) (a : Fin 3) : Pt n :=
  fun i => if i=t then a else x i

@[simp] theorem here (x : Pt n) (t : Fin n) (a : Fin 3) : set x t a t=a := by
  simp [set]

theorem there {i : Fin n} (h : i≠t) : set x t a i=x i := ite_eq_right h

@[simp] theorem stay (x : Pt n) (t : Fin n) : set x t (x t)=x := by
  funext i
  by_cases h : i=t
  · subst i; rw [here]
  exact there h

def Hit (p x : Pt n) := ∀ i, x i≠p i

theorem turn {p : Pt n} (j : Hit p x) (u : a≠p t) : Hit p (set x t a) := by
  intro i
  by_cases h : i=t
  · subst i; rw [here]; exact u
  rw [there h]
  exact j i

def Apart (a b c : Fin 3) := a≠b ∧ a≠c ∧ b≠c

end Ternary.TraceLine
