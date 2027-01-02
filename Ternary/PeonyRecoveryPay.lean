import Ternary.PeonyRecoveryMeasure

/-! The global cap controls the number of passing tests on one row. -/
namespace Ternary.PeonyRecovery
open Cycle Lift
set_option maxHeartbeats 22210000
set_option maxRecDepth 22216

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
theorem size_cap {a b s t u : Nat} (v : 0<u)
    (e : 2^a*s=u) (c : s≤t) (w : 2^b*t≤2*u) : b≤a+1 := by
  have j : 0<s := Nat.pos_of_ne_zero (by intro f;rw [f,Nat.mul_zero] at e;omega)
  have g : 2^b≤2^(a+1) := by
    apply Nat.le_of_mul_le_mul_right _ j
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ c) w
  apply Nat.le_of_not_gt
  intro h
  have t := Nat.pow_lt_pow_right (by decide : 1<2) h
  omega

end Ternary.PeonyRecovery
