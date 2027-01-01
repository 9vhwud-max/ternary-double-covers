import Ternary.SorrelSliceLight

/-! Uniform trit averaging preserves constants and order. -/
namespace Ternary.SorrelProfile
open Cycle Lift
set_option maxHeartbeats 14950000
set_option maxRecDepth 14956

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
def avg : {n : Nat} → (Point n → Rat) → Rat
  | 0,f => f ()
  | n+1,f => third*(avg (n:=n) (fun y => f (0,y))+
      avg (n:=n) (fun y => f (1,y))+avg (n:=n) (fun y => f (2,y)))

theorem constant (n : Nat) (a : Rat) : avg (n:=n) (fun _ => a)=a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg,ih]
    calc
      _ = 3*third*a := by grind
      _ = _ := by rw [thirds,Rat.one_mul]

theorem mono {f g : Point n → Rat} (h : ∀ y, f y≤g y) :
    avg f≤avg g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [avg,avg]
    apply Rat.mul_le_mul_of_nonneg_left _ (by decide +kernel)
    exact addLe (addLe (ih (fun y => h (0,y))) (ih (fun y => h (1,y)))) (ih (fun y => h (2,y)))

end Ternary.SorrelProfile
