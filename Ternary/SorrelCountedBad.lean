import Ternary.SorrelScreenFubini

/-! A test on the original point rather than a face projection. -/
namespace Ternary.SorrelCounted
open Cycle Lift
set_option maxHeartbeats 15110000
set_option maxRecDepth 15116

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
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
def checkBox (x : Face n) (j : Nat) (y : Point n) (b : Box n) : Rat :=
  if singletons x b≤j then hit b y else 0

def poor (A : List (Box n)) (x : Face n) (j : Nat) (y : Point n) :=
  tot A (checkBox x j y)

theorem patching (A : List (Box n)) (x : Face n) (j : Nat) (y z : Point n) :
    poor A x j (covers x y z)=bad A (relabel x z) j y := by
  apply SorrelSum.same
  intro b _
  unfold checkBox charge
  rw [SorrelScreen.copy]
  rfl

theorem positive (A : List (Box n)) (x : Face n) (j : Nat) (y : Point n) :
    0≤poor A x j y := by
  apply SorrelSum.nonneg
  intro b _
  unfold checkBox
  split
  · exact Rat.natCast_nonneg
  exact Rat.le_refl

end Ternary.SorrelCounted
