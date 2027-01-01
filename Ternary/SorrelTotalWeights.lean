import Ternary.SorrelScaleExpand

/-! Weights for each actual side and occurrence. -/
namespace Ternary.SorrelTotal
open Cycle Lift
set_option maxHeartbeats 14830000
set_option maxRecDepth 14836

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
def fee (p : Fee) (s : Side) := apply4 p (fun t => if good t s then 1 else 0)

def load : {n : Nat} → Plan n → Box n → Rat
  | 0,_,_ => 1
  | _+1,W,b => fee W.1 b.1 * load W.2 b.2

theorem one (p : Fee) (a : Letter) : fee p (.one a)=p (some a) := by
  have t : ∀ v : Letter, v=0 ∨ v=1 ∨ v=2 := by decide
  rcases t a with r|r|r <;> simp [fee,apply4,good,Side.hit,r] <;> grind

theorem pair (p : Fee) (a : Letter) :
    fee p (.omitOne a)=cash p-p (some a)+p none := by
  have t : ∀ v : Letter, v=0 ∨ v=1 ∨ v=2 := by decide
  rcases t a with r|r|r <;> simp [fee,apply4,good,Side.hit,cash,r] <;> grind

end Ternary.SorrelTotal
