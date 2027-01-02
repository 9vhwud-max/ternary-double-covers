import Ternary.JasmineCoinExchange

/-! Endpoint counts on one marked cube. -/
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
def price (r : Nat) (v : Bool) (B : Box n) (x : Window n) :=
  coin r (degree v B x) (degree (!v) B x)

theorem tally (h : vol x B=1) (v : Bool) :
    degree v B x+degree (!v) B x=singles B := by
  have e := IberisStars.rank h
  cases v <;> simp only [Bool.not_true,Bool.not_false] <;> omega

end Ternary.JasmineCensus
