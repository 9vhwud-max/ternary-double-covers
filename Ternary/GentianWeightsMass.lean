import Ternary.GentianWeightsLinear

/-! Exact volume and constant weights on that cube. -/
namespace Ternary.GentianWeights
open Cycle Lift
set_option maxHeartbeats 17880000
set_option maxRecDepth 17886

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
theorem weight (B : Box n) (k : Nat) :
    within B (fun _ => k)=k*2^n := by
  induction n with
  | zero => simp [within,census,seen]
  | succ n ih =>
    rw [step B true,ih, Nat.pow_succ]
    rw [←Nat.mul_assoc]
    omega

theorem population (B : Box n) :
    census 1 1 (fun x => seen true x B)=2^n := by
  simpa only [within,Nat.mul_one,Nat.one_mul] using weight B 1

end Ternary.GentianWeights
