import Ternary.JasmineWalkMass

/-! Clear only the denominators corresponding to singleton axes. -/
namespace Ternary.JasmineWalk
open Cycle Lift
set_option maxHeartbeats 18930000
set_option maxRecDepth 18936

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
open JasmineCensus
theorem exact_moment (r : Nat) (v : Bool) (B : Box n) :
    2^(singles B)*within B (price r v B)=expense r^(singles B)*2^n := by
  have t := GentianVariance.all_sides B
  rw [mass,←Nat.mul_assoc,Nat.mul_comm _ (expense _^_),Nat.mul_assoc,←Nat.pow_add]
  rw [Nat.add_comm (singles _),t]

end Ternary.JasmineWalk
