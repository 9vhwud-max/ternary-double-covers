import Ternary.PriceLayoutBill

/-! Fixing every balanced argument deletes the corresponding bends. -/
namespace Ternary.PriceForm
open Cycle Lift
set_option maxHeartbeats 8590000
set_option maxRecDepth 8596

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
open BalanceWeight (mix faces Outside)
open BalanceMixed (Sparse)
open TagSix (Rare)
open BalanceExterior (Local)
open PriceShape (endAt fixedAt)
theorem active {E : Bits d} {i : Fin d} (m : E i=true)
    (b : Bool) (y : Bits d) (t : Bool) :
    endAt E b (put y i t)=put (endAt E b y) i t := by
  funext k
  by_cases u : k=i
  · simp [endAt,mix,put,u,m]
  simp [endAt,mix,put,u]

theorem ignore {E : Bits d} {i : Fin d} (m : E i=false)
    (b : Bool) (y : Bits d) (t : Bool) :
    endAt E b (put y i t)=endAt E b y := by
  funext k
  by_cases u : k=i
  · simp [endAt,mix,u,m]
  simp [endAt,mix,put,u]

theorem internal (g : Tables d) {E : Bits d} {i j : Fin d}
    (m : E i=false ∨ E j=false) (n : i≠j) (s : Six) (b : Bool) (x : Bits d) :
    bend (fixedAt g E b s) i j x=0 := by
  rcases m with p|p
  · simp only [bend,slope,fixedAt,ignore p,Int.sub_self]
  unfold bend slope
  rw [swap _ (Ne.symm n),swap _ (Ne.symm n),swap _ (Ne.symm n),swap _ (Ne.symm n)]
  simp only [fixedAt,ignore p,Int.sub_self]

end Ternary.PriceForm
