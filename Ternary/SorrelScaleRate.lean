import Ternary.SorrelGateExchange

/-! The one-coordinate cost polynomial. -/
namespace Ternary.SorrelScale
open Cycle Lift
set_option maxHeartbeats 14820000
set_option maxRecDepth 14826

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
open SorrelBand (Symbol Fee Plan apply4 Positive integrate)
variable {W : Plan n} {p : Fee} {a b c : Rat}
def cash (p : Fee) := p (some 0)+p (some 1)+p (some 2)
def rate (p : Fee) (z : Rat) := cash p + z*p none
def product : {n : Nat} → Plan n → Rat → Rat
  | 0,_,_ => 1
  | _+1,W,z => rate W.1 z*product W.2 z

theorem localId (p : Fee) (a z : Rat) :
    apply4 p (fun t => if t.isNone then a*z else a)=rate p z*a := by
  simp only [apply4,rate,cash,Option.isNone,ite_true,Bool.false_eq_true,ite_false]
  grind

end Ternary.SorrelScale
