import Ternary.OleariaFluxInduction

/-! The total incoming pins are no more numerous than the unit cells. -/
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
theorem bound (h : ∀ S, S.Sublist P → a*bill X S<4*u) :
    face P (receive u a X)≤face P (site u a X) := by
  have w := induction_bound (base h)
  have e : ledger u a X []=receive u a X := by
    funext S
    rw [ledger,send_nil,Nat.add_zero]
  rwa [e] at w

end Ternary.OleariaFlux
