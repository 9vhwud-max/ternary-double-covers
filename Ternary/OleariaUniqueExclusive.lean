import Ternary.OleariaUniqueConflict

/-! A unit cell cannot have two held unused positions. -/
namespace Ternary.OleariaUnique
open Cycle Lift
set_option maxHeartbeats 21370000
set_option maxRecDepth 21376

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
open OleariaTrigger
open OleariaShift
open OleariaLimit
open OleariaExtend
open OleariaSkip
theorem exclusive (h : Roof u a X P (p::R)) (s : S.Sublist P)
    (e : a*bill X S=u) (v : held X S p=1) (t : q∈R) :
    held X S q=0 := by
  have d := h S s [p,q] (.cons_cons p (List.singleton_sublist.mpr t))
  rcases bit X S q with g | g
  · exact g
  rw [four v g,←Nat.mul_assoc,Nat.mul_comm a 4,Nat.mul_assoc,e] at d
  exact False.elim (Nat.lt_irrefl _ d)

end Ternary.OleariaUnique
