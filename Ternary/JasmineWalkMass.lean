import Ternary.JasmineCensusFace

/-! Sum the endpoint weight exactly. -/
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
theorem mass (r : Nat) (v : Bool) (B : Box n) :
    within B (price r v B)=expense r^(singles B)*2^(pairs B) := by
  induction n with
  | zero => simp [within,census,seen,price,degree,coin,singles,pairs]
  | succ n ih =>
    rw [step B v,←plus]
    simp only [face,times,ih B.2,singles,pairs]
    cases z : B.1 <;>
      simp only [isPair,Nat.sub_zero,Nat.sub_self,Nat.zero_add,Nat.pow_add,
        Nat.pow_one,↓reduceIte, Nat.reduceEqDiff] <;> grind

end Ternary.JasmineWalk
