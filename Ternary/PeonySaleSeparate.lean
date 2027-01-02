import Ternary.PeonyLockSame

/-! Read the separating entries in their original order. -/
namespace Ternary.PeonySale
open Cycle Lift
set_option maxHeartbeats 22320000
set_option maxRecDepth 22326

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
open PeonyRight
open PeonyHeld
open PeonyCode
open PeonyLock
noncomputable def splits (D : List (Entry α)) (q r : α → Bool) :=
  D.filter (fun d => has d.arm q != has d.arm r)

theorem separate (h : Model X p R B D) (a : x∈X)
    (u : ∀ s∈R++B, s x=(test q s == test r s)) (b : q∈R) (c : r∈R) :
    active D x=splits D q r := by
  apply List.filter_congr
  intro d w
  have g := (h.2 d w).2.1.subset
  have v : q∉d.leg := fun t => (parts h).2.2 q b (g t)
  have z : r∉d.leg := fun t => (parts h).2.2 r c (g t)
  rw [double_bit h a u w,join,join,absent.mpr v,absent.mpr z,Bool.or_false,Bool.or_false]

end Ternary.PeonySale
