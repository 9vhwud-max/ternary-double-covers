import Ternary.PeonyGatepostJoin

/-! A residual answer detects a single mask bit. -/
namespace Ternary.PeonyRight
open Cycle Lift
set_option maxHeartbeats 22280000
set_option maxRecDepth 22286

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
open PeonyFlip
open PeonyTurn
open PeonyGatepost
theorem mask (h : Model X p R B D) (a : x∈X)
    (u : ∀ r∈R++B, r x=test q r) (w : d∈D) :
    d.out x=has (d.arm++d.leg) q := by
  obtain ⟨l,r,t⟩ := h.2 d w
  have n := (PeonyWings.unique h.1.fair h.1.safe.pos).sublist (l.append r)
  rw [t _ a,negative h w,flip_code n (fun s e => u s ((l.append r).subset e))]
  cases has (d.arm++d.leg) q <;> rfl

end Ternary.PeonyRight
