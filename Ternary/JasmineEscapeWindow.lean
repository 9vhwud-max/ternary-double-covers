import Ternary.JasmineEscapeSingle

/-! A uniform choice of the block length in a fixed dimension. -/
namespace Ternary.JasmineEscape
open Cycle Lift
set_option maxHeartbeats 18960000
set_option maxRecDepth 18966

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
theorem window (h : 0<r) (t : n≤j*r^2) (B : Box n) (v : Bool) :
    2^j*within B (breach (2*j*r) v B) ≤ 2^n := by
  have z := GentianVariance.all_sides B
  exact single (j:=j) (l:=j) h (by rw [←Nat.two_mul,Nat.mul_comm r]; exact Nat.le_refl _) (by omega) v

end Ternary.JasmineEscape
