import Ternary.AsphodelCountClass

/-! A four-colour square estimate. -/
namespace Ternary.AsphodelDepth
open Cycle Lift
set_option maxHeartbeats 16270000
set_option maxRecDepth 16276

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
theorem square_pair (a b : Nat) : (a+b)^2≤2*(a^2+b^2) := by
  have := sq_amgm a b
  grind

theorem four (f : Fin 4 → Nat) : (sumI f)^2≤4*sumI (fun i => (f i)^2) := by
  have a := square_pair (f 0) (f 1)
  have b := square_pair (f 2) (f 3)
  have c := square_pair (f 0+f 1) (f 2+f 3)
  change (f 0+(f 1+(f 2+(f 3+0))))^2≤
    4*((f 0)^2+((f 1)^2+((f 2)^2+((f 3)^2+0))))
  grind

end Ternary.AsphodelDepth
