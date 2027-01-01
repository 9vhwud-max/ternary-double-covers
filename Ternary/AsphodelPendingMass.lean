import Ternary.AsphodelTermsWidth

/-! Pair-site mass and sum of squared widths. -/
namespace Ternary.AsphodelPending
open Cycle Lift
set_option maxHeartbeats 16320000
set_option maxRecDepth 16326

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
noncomputable def account (L : List (Box d)) (R : Nat) (t : Ink) :=
  doubleSum (pairBill L R t)

theorem square_sum (h : Double L) (R : Nat) (t : Ink) :
    doubleSum (fun p => (widthAt L R t p)^2)≤4*account L R t := by
  have a := (dwells d).mono (square_bound h R t)
  rw [(dwells d).mul] at a
  exact a

theorem mark_sum (L : List (Box d)) :
    doubleSum (d:=d) (fun p => countAt L p.2.2)=d^2*mass L := by
  simp only [doubleSum,axes_const,Brant.mass,Nat.pow_two,Nat.mul_assoc]

end Ternary.AsphodelPending
