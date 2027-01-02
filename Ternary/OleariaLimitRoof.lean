import Ternary.OleariaShiftReturn

/-! Bound all selections from the live and unused groups. -/
namespace Ternary.OleariaLimit
open Cycle Lift
set_option maxHeartbeats 21340000
set_option maxRecDepth 21346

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
def Roof (u a : Nat) (X : List α) (P R : List (α → Bool)) :=
  ∀ S, S.Sublist P → ∀ J, J.Sublist R → a*bill X (S++J)<4*u

theorem lower (h : Roof u a X P R) (v : Q.Sublist P) (w : S.Sublist R) :
    Roof u a X Q S := fun _ t _ s => h _ (t.trans v) _ (s.trans w)

end Ternary.OleariaLimit
