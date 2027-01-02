import Ternary.PeonyDoubleValues

/-! Count ordered pairs separated by one residual entry. -/
namespace Ternary.PeonyDouble
open Cycle Lift
set_option maxHeartbeats 22370000
set_option maxRecDepth 22376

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
open PeonySale
open PeonyBills
open PeonyRate
open PeonyTwo
open PeonyThree
noncomputable def opposite (R : List (α → Bool)) (d : Entry α) (q : α → Bool) :=
  (R.filter fun r => has d.arm q != has d.arm r).length

theorem cut (n : R.Nodup) (s : d.arm.Sublist R) :
    total R (opposite R d)=2*(d.arm.length*(R.length-d.arm.length)) := by
  have v := submask n s
  have w := (List.filter_append_perm (has d.arm) R).length_eq
  rw [List.length_append,v] at w
  have f : (R.filter fun r => !has d.arm r).length=R.length-d.arm.length := by omega
  have a : ∀ q, opposite R d q=
      if has d.arm q then R.length-d.arm.length else d.arm.length := by
    intro q
    unfold opposite
    cases b : has d.arm q
    · simp [v]
    simpa using f
  rw [show opposite R d=fun q => if has d.arm q then R.length-d.arm.length
        else d.arm.length from funext a,prices,v,f,Nat.mul_comm (R.length-d.arm.length)]
  omega

end Ternary.PeonyDouble
