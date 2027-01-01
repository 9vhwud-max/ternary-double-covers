import Ternary.SorrelTailPrice

/-! The fixed and free coordinates of an actual face. -/
namespace Ternary.SorrelError
open Cycle Lift
set_option maxHeartbeats 14770000
set_option maxRecDepth 14776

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
abbrev Face := Word (Option Letter)
def count : {n : Nat} → Face n → Nat
  | 0,_ => 0
  | _+1,x => if x.1.isNone then count x.2 + 1 else count x.2

def good : Option Letter → Side → Bool
  | none, .one _ => false
  | none, .omitOne _ => true
  | some a,s => decide (s.hit a=1)

def fits : {n : Nat} → Face n → Box n → Bool
  | 0,_,_ => true
  | _+1,x,b => good x.1 b.1 && fits x.2 b.2

def tag : Side → Letter
  | .one a | .omitOne a => a

theorem localHit (s : Side) (p : good none s=true) (a : Letter) (h : a≠tag s) :
    s.hit a=1 := by
  cases s <;> simp [tag,good,Side.hit] at * <;> grind

end Ternary.SorrelError
