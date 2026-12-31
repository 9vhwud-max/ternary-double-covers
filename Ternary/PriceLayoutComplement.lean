import Ternary.PriceShapePhysical

/-! One aggregate mask for all balanced axes. -/
namespace Ternary.PriceLayout
open Cycle Lift
set_option maxHeartbeats 8580000
set_option maxRecDepth 8586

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
def outsideMask (E : Bits d) := fun i => !(E i)

theorem off (E : Bits d) (x : Bits d) :
    erase (outsideMask E) x=endAt E false x := by
  funext i
  cases u : E i <;> simp [outsideMask,endAt,mix,erase,u]

theorem onFace (E : Bits d) (x : Bits d) :
    upper (outsideMask E) x=endAt E true x := by
  funext i
  rw [BalanceEdges.above]
  cases u : E i <;> simp [outsideMask,endAt,mix,u]

theorem flat {W : Atlas d} {g : Tables d} {E : Bits d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (v : Outside W E) :
    Flat (outsideMask E) (total g) := by
  intro i j e r t y
  exact PriceOrder.flat f h n e ⟨v i (by simpa [outsideMask] using r),
    v j (by simpa [outsideMask] using t)⟩ y

end Ternary.PriceLayout
