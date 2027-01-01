import Ternary.AsphodelPointsCharge

/-! The width is supported on sites with exactly two marks. -/
namespace Ternary.AsphodelTerms
open Cycle Lift
set_option maxHeartbeats 16310000
set_option maxRecDepth 16316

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
theorem absent (h : Double L) (a : countAt L z≠2) (R : Nat) (t : Ink) (i j : Fin d) :
    widthAt L R t (i,j,z)=0 := by
  have e (k : Fin d) : entry L R t i j k z=0 :=
    no (fun p : LinkTwo L R z t i j k => a (AsphodelOther.end_point h p.first))
  simp only [widthAt,e,sumI_zero]

theorem width_support (h : Double L) (R : Nat) (t : Ink) (p : PairSite d)
    (w : 0<widthAt L R t p) : 2≤countAt L p.2.2 := by
  rcases p with ⟨i,j,v⟩
  by_cases e : countAt L v=2
  · exact Nat.le_of_eq e.symm
  rw [absent h e] at w
  contradiction

end Ternary.AsphodelTerms
