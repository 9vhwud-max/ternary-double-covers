import Ternary.AsphodelCashColumn

/-! Sum both orders of the opening columns. -/
namespace Ternary.AsphodelCash
open Cycle Lift
set_option maxHeartbeats 16360000
set_option maxRecDepth 16366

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
open AsphodelWindow
open AsphodelTrade
theorem column_budget (h : Double L) (R : Nat) (t : Ink) :
    grossFour (columnPart L R t) ≤ 12*R*d^2*mass L := by
  rw [grossFour,last_row]
  apply Nat.le_trans (triple_mono (one_column L R t))
  rw [triple_mul]
  have a := Nat.mul_le_mul_left R (dirty_sum h)
  grind

theorem two_orders (L : List (Box d)) (R : Nat) (t : Ink) :
    grossFour (fun i j k l => columnPart L R t j i k l)=grossFour (columnPart L R t) :=
  swap_rows (fun i j k l => Brant.tally (columnPart L R t i j k l))

end Ternary.AsphodelCash
