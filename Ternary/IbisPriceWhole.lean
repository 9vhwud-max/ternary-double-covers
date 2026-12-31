import Ternary.IbisPriceBounds

/-! The ambient endpoints and a witness to non-full rank. -/
namespace Ternary.IbisPrice
open Cycle Lift
set_option maxHeartbeats 10760000
set_option maxRecDepth 10766

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
def full (n : Nat) : Set n := fun _ => true
def nil (n : Nat) : Set n := fun _ => false

theorem whole (n : Nat) : rank (full n)=2^n := by
  apply Nat.le_antisymm (cap _)
  rw [←TraceShell.size]
  exact lower (fun _ _ => rfl) (TraceEdge.free n)

theorem void (n : Nat) : rank (nil n)=0 :=
  Nat.eq_zero_of_le_zero (upper (A:=[]) fun _ _ _ _ h => by cases h)

theorem short (h : rank X<2^n) : ∃ f, Even f ∧ IbisRegion.Zero X f ∧ ∃ x, f x=true := by
  obtain ⟨A,p,e⟩ := witness X
  apply Classical.byContradiction
  intro q
  have z : Total Even A := by
    intro f u t x
    cases b : f x with
    | false => rfl
    | true => exact False.elim (q ⟨f,u,p.2.2 f u t,x,b⟩)
  have b := TraceSpan.large z
  omega

end Ternary.IbisPrice
