import Ternary.AsphodelPointsChoose

/-! Bound the squared width by the aggregate pair bill. -/
namespace Ternary.AsphodelPoints
open Cycle Lift
set_option maxHeartbeats 16300000
set_option maxRecDepth 16306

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
noncomputable def pairBill (L : List (Box d)) (R : Nat) (t : Ink) (p : PairSite d) :=
  sumI (fun k => sumI (fun l => debitAt L R t p.2.2 p.1 p.2.1 k l))

theorem occupied (h : Double L) (s : Seats L z b e) (R : Nat) (t : Ink) (i j : Fin d) :
    (widthAt L R t (i,j,z))^2≤4*pairBill L R t (i,j,z) := by
  obtain ⟨w,good⟩ := assign h s R t i j
  apply four_classes (fun k => entry L R t i j k z) w (debitAt L R t z i j)
  intro k l p
  by_cases a : LinkTwo L R z t i j k
  case neg => rw [entry,no a,Nat.zero_mul];exact Nat.zero_le _
  by_cases c : LinkTwo L R z t i j l
  case neg => rw [entry,entry,no c,Nat.mul_zero];exact Nat.zero_le _
  have r := good k a
  rw [p] at r
  rw [entry,entry,yes a,yes c,Nat.one_mul]
  exact colour_cost h r (good l c)

end Ternary.AsphodelPoints
