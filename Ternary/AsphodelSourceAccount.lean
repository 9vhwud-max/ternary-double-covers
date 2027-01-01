import Ternary.AsphodelDemandSplit

/-! The selected account with its parent term. -/
namespace Ternary.AsphodelSource
open Cycle Lift
set_option maxHeartbeats 16380000
set_option maxRecDepth 16386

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
open AsphodelCash
open AsphodelDemand
theorem bill_total (h : Double L) (R : Nat) (t : Ink) :
    account L R t ≤
      31*R*d^2*mass L+(16*R^2+512*(R+1)^2)*d^2*haze L := by
  rw [all_parts,two_orders]
  have a := two_paths L R
  have b := pair_budget h R t
  have c := column_budget h R t
  grind

end Ternary.AsphodelSource
