import Ternary.SorrelControlExact

/-! The tilted plan for a given face. -/
namespace Ternary.SorrelAccumulate
open Cycle Lift
set_option maxHeartbeats 14860000
set_option maxRecDepth 14866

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
def localWeight (z : Rat) (h t : Symbol) : Rat :=
  match h,t with
  | none,none => 2*(1-z)
  | none,some _ => z
  | some a,some b => if b=a then 1 else 0
  | some _,none => 0

def plan (z : Rat) : {n : Nat} → Face n → Plan n
  | 0,_ => ()
  | _+1,x => (localWeight z x.1,plan z x.2)

theorem pos (u : 0≤a) (v : a≤1) (h t : Symbol) : 0≤localWeight a h t := by
  cases h <;> cases t <;> simp only [localWeight] <;> grind

theorem positive (u : 0≤a) (v : a≤1) (x : Face n) :
    Positive (plan a x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Positive,plan]
    exact ⟨pos u v _,ih _⟩

end Ternary.SorrelAccumulate
