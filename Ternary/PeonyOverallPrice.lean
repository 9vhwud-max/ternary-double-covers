import Ternary.PeonyDoubleCut

/-! A quadratic arm-length budget from all pairs at once. -/
namespace Ternary.PeonyOverall
open Cycle Lift
set_option maxHeartbeats 22380000
set_option maxRecDepth 22386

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
open PeonyDouble
theorem price_all (h : Model X p R B D) :
    total D (fun d => d.arm.length*(R.length-d.arm.length))≤(R.length-1)*R.length := by
  have b := bound R (fun q => total R (fun r => (splits D q r).length))
    (fun q a => near h a)
  have e : total R (fun q => total R (fun r => (splits D q r).length))=
      total R (fun q => total D (fun d => opposite R d q)) := by
    apply same_total
    intro q _
    exact (exchange D R (fun d r => has d.arm q != has d.arm r)).symm
  rw [e,swap_total R D (fun q d => opposite R d q),Nat.mul_assoc] at b
  have v := same_total D (fun d => total R (opposite R d))
    (fun d => 2*(d.arm.length*(R.length-d.arm.length)))
    (fun d a => cut (parts h).1 (h.2 d a).1)
  rw [v] at b
  have z : ∀ (f : Entry α → Nat), total D (fun d => 2*f d)=2*total D f := by
    intro f
    clear b v e h
    induction D with
    | nil => rfl
    | cons d D ih => rw [total_cons,total_cons,ih,Nat.mul_add]
  rw [z] at b
  omega

end Ternary.PeonyOverall
