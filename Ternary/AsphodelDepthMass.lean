import Ternary.AsphodelDepthFour

/-! Give each input one colour only. -/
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
def bucket (f : Fin d → Nat) (p : Fin d → Fin 4) (u : Fin 4) (k : Fin d) :=
  (if u=p k then 1 else 0)*f k

theorem distribute (f : Fin d → Nat) (p : Fin d → Fin 4) :
    sumI (fun u => sumI (bucket f p u))=sumI f := by
  rw [across (bucket f p)]
  apply axis_eq
  intro k
  simp only [bucket,axis_mul,sumI_delta,Nat.one_mul]

end Ternary.AsphodelDepth
