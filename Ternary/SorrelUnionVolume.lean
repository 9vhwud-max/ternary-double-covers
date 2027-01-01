import Ternary.SorrelAccumulatePrice

/-! Counting the box on the remaining face. -/
namespace Ternary.SorrelUnion
open Cycle Lift
set_option maxHeartbeats 14870000
set_option maxRecDepth 14876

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
open SorrelScale (cash rate product)
open SorrelTotal (fee load)
open SorrelConstant (total shrink)
open SorrelAccumulate (localWeight plan bridge)
def thin : Side → Nat
  | .one _ => 1
  | .omitOne _ => 0

def size : Side → Nat
  | .one _ => 1
  | .omitOne _ => 2

def singletons : {n : Nat} → Face n → Box n → Nat
  | 0,_,_ => 0
  | _+1,x,b => (if x.1.isNone then thin b.1 else 0)+singletons x.2 b.2

def span : Symbol → Side → Nat
  | some a,s => s.hit a
  | none,s => size s

def vol : {n : Nat} → Face n → Box n → Nat
  | 0,_,_ => 1
  | _+1,x,b => span x.1 b.1*vol x.2 b.2

theorem frozen (z : Rat) (a : Letter) (s : Side) :
    fee (localWeight z (some a)) s=(s.hit a:Rat) := by
  have t : ∀ v : Letter, v=0 ∨ v=1 ∨ v=2 := by decide
  cases s with
  | one b =>
    rw [SorrelTotal.one]
    simp only [localWeight,Side.hit]
    split <;> split <;> simp_all
  | omitOne b =>
    rw [SorrelTotal.pair]
    rcases t a with r|r|r <;> rcases t b with l|l|l <;>
      simp [cash,localWeight,Side.hit,r,l] <;> decide +kernel

end Ternary.SorrelUnion
