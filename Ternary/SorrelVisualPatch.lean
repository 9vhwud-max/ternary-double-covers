import Ternary.SorrelProfileLinear

/-! Filling many faces from one ambient word. -/
namespace Ternary.SorrelVisual
open Cycle Lift
set_option maxHeartbeats 14960000
set_option maxRecDepth 14966

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
def patch : {n : Nat} → Face n → Point n → Point n
  | 0,_,_ => ()
  | _+1,x,y => (x.1.getD y.1,patch x.2 y.2)

theorem side (s : Side) :
    (s.hit 0:Rat)+s.hit 1+s.hit 2=span none s := by
  have t : ∀ v : Letter, v=0 ∨ v=1 ∨ v=2 := by decide
  cases s with
  | one a => rcases t a with h|h|h <;> subst a <;> decide +kernel
  | omitOne a => rcases t a with h|h|h <;> subst a <;> decide +kernel

theorem frozen (a : Letter) (s : Side) (z : Rat) :
    third*((s.hit a:Rat)*z+s.hit a*z+s.hit a*z)=(s.hit a:Rat)*z := by
  calc
    _ = 3*third*((s.hit a:Rat)*z) := by grind
    _ = _ := by rw [thirds,Rat.one_mul]

end Ternary.SorrelVisual
