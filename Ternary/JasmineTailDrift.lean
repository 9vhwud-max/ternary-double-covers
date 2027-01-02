import Ternary.JasmineTailDegree

/-! A quota incurs a large drift only on a one-sided tail. -/
namespace Ternary.JasmineTail
open Cycle Lift
set_option maxHeartbeats 18970000
set_option maxRecDepth 18976

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
open JasmineCensus
open JasmineWalk
open JasmineChance
open JasmineTilt
open JasmineEscape
open GentianLedger GentianLift GentianMeeting
variable {H : Nat} {A : List (Box n)}
theorem drift_bound (D H : Nat) (v : Bool) (B : Box n) (A : List (Box n))
    (x : Window n) :
    drift H v B A x≤drift H (!v) B A x+D*kept H (units A x)+
      H*singles B*breach D v B x := by
  unfold drift breach
  split
  · have p := Nat.mul_le_mul (ceiling v B x) (room_left H (units A x))
    rw [Nat.mul_one,Nat.mul_comm H]
    omega
  · have e := Nat.mul_le_mul_right (kept H (units A x))
      (show degree v B x≤degree (!v) B x+D by omega)
    rw [Nat.add_mul] at e
    omega

end Ternary.JasmineTail
