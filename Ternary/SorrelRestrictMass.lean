import Ternary.SorrelCapEnergy

/-! Three-way equality weights and one unrestricted slot. -/
namespace Ternary.SorrelRestrict
open Cycle Lift
set_option maxHeartbeats 13960000
set_option maxRecDepth 13966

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
open SorrelPanel (letters half halves)
open SorrelCap (energy)
def third : Rat := 1/3
def mean (a : Rat) := (1+2*a)*third
def cost (a : Rat) : Slot → Rat
  | none => a
  | some _ => 1-a

def keep (x : Letter) : Slot → Rat
  | none => 1
  | some t => if t=x then 1 else 0

def avg : Slot → Rat
  | none => 1
  | some _ => third

theorem thirds : 3*third=1 := by decide +kernel

theorem nonneg (h : 0≤a) (u : a≤1) (t : Slot) : 0≤cost a t := by
  cases t <;> simp only [cost] <;> grind

theorem both (a : Rat) (x y : Letter) :
    tot alphabet (fun t => cost a t*(keep x t*keep y t))=
      if x=y then 1 else a := by
  have p : ∀ u : Letter, 0=u ∨ 1=u ∨ 2=u := by decide
  have g := p x
  have k := p y
  simp only [alphabet,SorrelSum.cons,SorrelSum.empty,cost,keep]
  grind

end Ternary.SorrelRestrict
