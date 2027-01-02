import Ternary.PrimroseWeightFactor

/-! Scale the left and right sides of the power estimate. -/
namespace Ternary.PrimroseWeight
open Cycle Lift
set_option maxHeartbeats 23330000
set_option maxRecDepth 23336

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
theorem both (v : ((a+b : Nat) : Rat)*u=(a : Rat)) (X : List α)
    (P : List (α → Bool)) (k : Nat) :
    let t := ((((a+b)^k*(a+b)^P.length) : Nat) : Rat)
    t*volume u X P=(((a+b)^k*mass a b X P : Nat) : Rat) ∧
    t*((X.length : Rat)*(1+u^k))=
      ((((a+b)^k+a^k)*((a+b)^P.length*X.length) : Nat) : Rat) := by
  constructor
  · rw [Rat.natCast_mul,Rat.mul_assoc,PrimroseCube.convert v,Rat.natCast_mul]
  rw [←factor v,←Rat.mul_assoc,←Rat.natCast_mul,Nat.mul_assoc]

end Ternary.PrimroseWeight
