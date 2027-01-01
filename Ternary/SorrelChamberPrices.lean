import Ternary.SorrelCollisionMeeting

/-! A free equality slot and three exclusion slots. -/
namespace Ternary.SorrelChamber
open Cycle Lift
set_option maxHeartbeats 13890000
set_option maxRecDepth 13896

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
def weight (q : Rat) : Slot → Rat
  | none => 1-2*q
  | some _ => q

def ticket (q : Rat) (u v : Letter) : Slot → Rat
  | none => if u=v then 1-2*q else 0
  | some t => if t≠u ∧ t≠v then q else 0

theorem total (q : Rat) : tot alphabet (weight q)=1+q := by
  simp only [alphabet,SorrelSum.cons,SorrelSum.empty,weight]
  grind

theorem value (q : Rat) (u v : Letter) :
    tot alphabet (ticket q u v) = if u=v then 1 else q := by
  simp only [alphabet,SorrelSum.cons,SorrelSum.empty,ticket]
  have f : ∀ z : Letter, z=0 ∨ z=1 ∨ z=2 := by decide
  have h := f u
  have k := f v
  grind

theorem ok (p : 0≤a) (r : 2*a≤1) (u v : Letter) (t : Slot) :
    0≤ticket a u v t ∧ ticket a u v t≤weight a t := by
  cases t <;> simp only [ticket,weight] <;> split <;> grind

end Ternary.SorrelChamber
