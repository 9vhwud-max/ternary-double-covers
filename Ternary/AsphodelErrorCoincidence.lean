import Ternary.AsphodelDepthMass

/-! A pair can contribute in only one class. -/
namespace Ternary.AsphodelError
open Cycle Lift
set_option maxHeartbeats 16280000
set_option maxRecDepth 16286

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
theorem same_bucket (f : Fin d → Nat) (p : Fin d → Fin 4) (k l : Fin d) :
    sumI (fun u => bucket f p u k * bucket f p u l) =
      if p k=p l then f k*f l else 0 := by
  have a (u : Fin 4) :
      bucket f p u k * bucket f p u l =
        (if u=p k then 1 else 0)*(if p k=p l then f k*f l else 0) := by
    by_cases h : u=p k
    · subst u; simp [bucket];split <;> simp_all
    simp [bucket,h]
  simp only [a,axis_mul,sumI_delta,Nat.one_mul]

end Ternary.AsphodelError
