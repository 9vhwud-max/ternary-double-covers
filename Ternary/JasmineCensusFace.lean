import Ternary.JasmineCensusBranches

/-! Compute the contribution from a single axis. -/
namespace Ternary.JasmineCensus
open Cycle Lift
set_option maxHeartbeats 18920000
set_option maxRecDepth 18926

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
theorem face (r : Nat) (v : Bool) (B : Box (n+1)) (x : Window n) :
    price r v B (endAt B.1 v,x)+price r v B (endAt B.1 (!v),x)=
    (if isPair B.1=0 then expense r else 2)*price r v B.2 x := by
  have e := GentianCombine.degrees v B x
  unfold price
  rw [e.1,e.2.1,e.2.2.1,e.2.2.2]
  cases z : B.1 <;> simp only [isPair,Nat.sub_zero,Nat.sub_self,Nat.zero_add]
  · exact JasmineCoin.lift _ _ _
  · simp; omega

end Ternary.JasmineCensus
