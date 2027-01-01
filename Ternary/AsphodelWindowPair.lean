import Ternary.AsphodelWindowCeilings

/-! The moving-pair cost sees a square of the selected source degree. -/
namespace Ternary.AsphodelWindow
open Cycle Lift
set_option maxHeartbeats 16340000
set_option maxRecDepth 16346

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
open AsphodelDock
open AsphodelCount
open AsphodelDepth
open AsphodelError
open AsphodelZones
open AsphodelPoints
open AsphodelTerms
open AsphodelPending
open AsphodelPull
theorem bill_at (L : List (Box d)) (R : Nat) (t : Ink) (k l : Fin d) (z : Window d) :
    sumI (fun i => sumI (fun j => pairPart L R t i j k l z)) ≤
      min (R*d) (R^2)*blemish L k l z := by
  have e := Nat.mul_le_mul_right (blemish L k l z) (two_caps L R (child z k t))
  simp only [pairPart,axis_mul,sumI_mul]
  rw [Nat.pow_two (loadR ..)] at e
  exact e

end Ternary.AsphodelWindow
