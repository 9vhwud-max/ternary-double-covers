import Ternary.SorrelVisualMeasure

/-! The bad-incidence observable on the ambient cube. -/
namespace Ternary.SorrelExtreme
open Cycle Lift
set_option maxHeartbeats 14970000
set_option maxRecDepth 14976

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
open SorrelVisual (patch)
def charge (x : Face n) (j : Nat) (y : Point n) (b : Box n) : Rat :=
  if singletons x b≤j then hit b (patch x y) else 0

def bad (A : List (Box n)) (x : Face n) (j : Nat) (y : Point n) :=
  tot A (charge x j y)

theorem nonneg (x : Face n) (j : Nat) (y : Point n) (b : Box n) :
    0≤charge x j y b := by
  unfold charge
  split
  · exact Rat.natCast_nonneg
  exact Rat.le_refl

theorem positive (A : List (Box n)) (x : Face n) (j : Nat) (y : Point n) :
    0≤bad A x j y :=
  SorrelSum.nonneg (fun b _ => nonneg x j y b)

theorem one (x : Face n) (j : Nat) (b : Box n) :
    3^count x*avg (n:=n) (fun y => charge x j y b)=low x j b := by
  by_cases p : singletons x b≤j
  · simp only [charge,low,p,ite_true]
    exact SorrelVisual.occurrence x b
  simp only [charge,low,p,ite_false,SorrelProfile.constant,Rat.mul_zero]
  rfl

end Ternary.SorrelExtreme
