import Ternary.OleariaSpendSplit

/-! Simultaneously pay for all retained and all skipped positions. -/
namespace Ternary.OleariaFlux
open Cycle Lift
set_option maxHeartbeats 21460000
set_option maxRecDepth 21466

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace
open OleariaCube
open OleariaOut
open OleariaIn
open OleariaCross
open OleariaTrack
open OleariaSpend
theorem induction_bound (h : Roof u a X P R) :
    face P (ledger u a X R) ≤ face P (site u a X) := by
  induction P generalizing X R a with
  | nil => exact base_spend h
  | cons p P ih =>
    rw [branches,recurse]
    have t : (fun S => site u a X (p::S))=site u (2*a) (X.filter p) :=
      funext (at_head u a X p)
    rw [t]
    exact Nat.add_le_add (ih (OleariaSkip.move h)) (ih (OleariaExtend.select h))

end Ternary.OleariaFlux
