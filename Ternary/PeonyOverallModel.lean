import Ternary.PeonyOverallPrice

/-! A signed pivot model with disjoint legs and bounded row distances. -/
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
structure Network (X : List α) (p : α → Bool) (R B : List (α → Bool))
    (D : List (Entry α)) : Prop where
  model : Model X p R B D
  neg : ∀ d∈D, d.sign=false
  apart : D.Pairwise (fun d e => Apart d.leg e.leg)
  radius : ∀ q∈R, (arms D q).length≤2
  diameter : ∀ q∈R, ∀ r∈R, (splits D q r).length≤2
  legs_total : total D (fun d => d.leg.length)≤B.length
  arms_total : total D (fun d => d.arm.length)≤2*R.length
  pairs_total : total D (fun d => d.arm.length*(R.length-d.arm.length))≤(R.length-1)*R.length

theorem network (h : Safe X P k) (a : Doubles X P) :
    ∃ p R B, ∃ D : List (Entry α),
      P.Perm (table p R B D) ∧ k≤R.length+1 ∧ Network X p R B D := by
  obtain ⟨p,R,B,D,e,b,c⟩ := ready h a
  exact ⟨_,_,_,_,e,b,c,fun _ v => negative c v,disjoint (all_legs c),
    fun _ v => at_most_two c v,fun _ v _ w => distance c v w,
    (PeonyTwo.load c).1,(PeonyTwo.load c).2,price_all c⟩

end Ternary.PeonyOverall
