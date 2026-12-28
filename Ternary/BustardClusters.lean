import Ternary.BustardConverse

/-! The incidence relation, after adjoining equality, is an equivalence relation. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

theorem visible_broad {i j : Fin d} (p : Panel A) (t : Twice A)
    (r : i≠j) (h : Visible A i j) : broad A i j := by
  match d with
  | 0 | 1 => omega
  | d+2 =>
    obtain ⟨R,a,b⟩ := double_order (show (0 : Fin (d+2))≠(0 : Fin (d+1)).succ by simp)
      (Ne.symm r)
    rw [←b,←a,←order_arc]
    apply visible_head (order_panel R p) (order_twice R t)
    rw [order_visible,a,b]
    exact reflect h

theorem reverse {i j : Fin d} (p : Panel A) (t : Twice A) (u : broad A i j) :
    broad A j i :=
  visible_broad p t (by rintro rfl;exact Raven.never_loop _ _ u) (reflect (arc_visible p u))

theorem close {i j k : Fin d} (p : Panel A) (t : Twice A)
    (u : broad A i j) (v : broad A i k) (s : j≠k) : broad A j k :=
  visible_broad p t s (triangle p t u v s)

def togetherAt (A : List (Box d)) (i j : Fin d) : Prop := i=j ∨ broad A i j

theorem clusters (p : Panel A) (t : Twice A) : Equivalence (togetherAt A) := by
  constructor
  · exact fun _ => .inl rfl
  · intro i j h
    rcases h with e|u
    · exact .inl e.symm
    exact .inr (reverse p t u)
  intro i j k u v
  rcases u with rfl|u
  · exact v
  rcases v with rfl|v
  · exact .inr u
  by_cases e : i=k
  · exact .inl e
  exact .inr (close p t (reverse p t u) v e)

end Ternary.Bustard
