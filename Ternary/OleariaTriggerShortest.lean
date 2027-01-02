import Ternary.OleariaFullAll

/-! Find a minimal doubling inside any upper cell. -/
namespace Ternary.OleariaTrigger
open Cycle Lift
set_option maxHeartbeats 21320000
set_option maxRecDepth 21326

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
def Jump (u a : Nat) (X : List α) (P : List (α → Bool)) :=
  ∀ Q, Q.Sublist P → a*bill X Q≤u ∨ a*bill X Q=2*u

theorem shortest (e : P.length≤n) (h : Jump u a X P) (v : a*bill X P=2*u) :
    ∃ S, S.Sublist P ∧ Peak u a X S := by
  induction n generalizing P with
  | zero =>
    exact ⟨P,.refl _,v,fun _ _ l => False.elim (by omega)⟩
  | succ n ih =>
    by_cases t : ∃ R, R.Sublist P ∧ R.length<P.length ∧ u<a*bill X R
    · obtain ⟨R,g,s,b⟩ := t
      have f := (h R g).resolve_left (Nat.not_le.mpr b)
      obtain ⟨S,c,d⟩ := ih (P:=R) (by omega) (fun _ w => h _ (w.trans g)) f
      exact ⟨S,c.trans g,d⟩
    refine ⟨P,.refl _,v,?_⟩
    intro Q r l
    exact Nat.le_of_not_gt (fun b => t ⟨Q,r,l,b⟩)

end Ternary.OleariaTrigger
