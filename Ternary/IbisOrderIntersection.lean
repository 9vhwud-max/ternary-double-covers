import Ternary.IbisOrderCover

/-! Any two regions of deficient rank miss a common point. -/
namespace Ternary.IbisOrder
open Cycle Lift
set_option maxHeartbeats 10770000
set_option maxRecDepth 10776

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
theorem cover (t : ∀ x, X x=true ∨ Y x=true)
    (q : rank Y<2^n) : rank X=2^n := by
  apply Nat.le_antisymm (IbisPrice.cap _)
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨F,u,a,x,v⟩ := IbisPrice.short l
  obtain ⟨G,p,b,y,k⟩ := IbisPrice.short q
  obtain ⟨z,m,r⟩ := TraceMeet.intersect u p v k
  rcases t z with e|e
  · rw [a z e] at m; contradiction
  rw [b z e] at r; contradiction

theorem gap (p : rank X<2^n) (q : rank Y<2^n) :
    ∃ x, X x=false ∧ Y x=false := by
  apply Classical.byContradiction
  intro u
  have v : ∀ x, X x=true ∨ Y x=true := by
    intro x
    cases a : X x with
    | true => exact Or.inl rfl
    | false =>
      cases b : Y x with
      | true => exact Or.inr rfl
      | false => exact False.elim (u ⟨x,a,b⟩)
  exact Nat.ne_of_lt p (cover v q)

end Ternary.IbisOrder
