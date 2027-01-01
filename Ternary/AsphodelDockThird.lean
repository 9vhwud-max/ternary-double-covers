import Ternary.AsphodelDockSum

/-! Control the retained third moment by three traces. -/
namespace Ternary.AsphodelDock
open Cycle Lift
set_option maxHeartbeats 16250000
set_option maxRecDepth 16256

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
open AsphodelTrace3
open AsphodelPair
open AsphodelAxis
open Lightwing (pickup pickup_cost)
open AsphodelOuter
open Goosefinch (scratches scratch_bound)
open AsphodelFlow
open AsphodelTotal
noncomputable def thirdCost (L : List (Box d)) (R : Nat) :=
  Brant.tally (fun v => (loadR L R v)^3)

theorem third_bound (h : Double L) (R : Nat) :
    thirdCost L R ≤ 2*sum3 (traceSum L R)+6*R*scratches L := by
  have a := census_mono 1 1 (cubic_local h R)
  simp only [census_add,census_mul] at a
  exact Nat.le_trans a (Nat.add_le_add (Nat.mul_le_mul_left _ (capture_sum L R)) (Nat.le_refl _))

end Ternary.AsphodelDock
