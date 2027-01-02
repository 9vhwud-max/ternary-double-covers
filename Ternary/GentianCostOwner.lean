import Ternary.GentianCostBill

/-! Every eligible partner is visible below the threshold. -/
namespace Ternary.GentianCost
open Cycle Lift
set_option maxHeartbeats 18100000
set_option maxRecDepth 18106

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
open GentianEdge
open GentianBudget
open GentianShift
open GentianProject
open GentianHead
open GentianSplit
open GentianTail
open GentianOrder
open GentianLift
open GentianCombine
open GentianEnergy
open GentianVariance
open GentianSquare
open GentianDrift
open GentianCeiling
open FuchsiaLocal (part)
open FuchsiaSelect (flag paidFlag)
open FuchsiaTransfer (CoMarks)
variable {l : Nat}
open GentianBalance
open GentianFilter
theorem enters (u : C∈A) (c : vol x C=1) (p : 0<span v B C) (d : span (!v) B C≤t) :
    C∈units (pool v t B A) x :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨u,decide_eq_true ⟨p,d⟩⟩,decide_eq_true c⟩

theorem visible (m : (units A x).length≤H+1) (u : B∈A) (b : vol x B=1)
    (e : C∈units (pool v t B A) x) :
    span v B C≤bill H t v A x B := by
  have a := strict v t (x:=x) (A:=A) (B:=B)
    (List.mem_filter.mpr ⟨u,decide_eq_true b⟩)
  rw [bill,marked,ite_eq_left b,Nat.one_mul,charge,whole,ite_eq_left (by omega)]
  exact part (span v B) e

end Ternary.GentianCost
