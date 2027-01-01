import Ternary.AsphodelTermsSupport

/-! The uncoloured square estimate, including empty sites. -/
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
theorem square_bound (h : Double L) (R : Nat) (t : Ink) (p : PairSite d) :
    (widthAt L R t p)^2≤4*pairBill L R t p := by
  rcases p with ⟨i,j,v⟩
  by_cases e : countAt L v=2
  · obtain ⟨b,e',p⟩ := two_slots (show (units L v).length=2 from e)
    exact occupied h (show Seats L v b e' from .inl p) R t i j
  rw [absent h e]
  simp

end Ternary.AsphodelTerms
