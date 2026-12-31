import Ternary.PriceBlockTranslation

/-! Decreasing axes survive translation to the other sample. -/
namespace Ternary.PriceBlock
open Cycle Lift
set_option maxHeartbeats 8620000
set_option maxRecDepth 8626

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
open PriceTemplate (low high lowerBill upperBill)
def Earn (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d)
    (s : Six) (y : Bits d) :=
  upperBill W (fixedAt g E false) e s y<lowerBill W (fixedAt g E false) e s y

def Trigger (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d)
    (s : Six) (y : Bits d) (i : Fin d) :=
  E i=true ∧ special e (W s) i=true ∧
    fixedAt g E false s (put (low e (W s) y) i true)<fixedAt g E false s (low e (W s) y)

theorem find {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    {s : Six} {y : Bits d} (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (r : Sparse W E e) (a : Earn W g E e s y) :
    ∃ i, Trigger W g E e s y i := by
  obtain ⟨i,u,v⟩ := PriceSample.witness (PriceForm.affine f h n r false s) y a
  refine ⟨i,?_,u,v⟩
  cases m : E i
  · simp only [fixedAt,PriceForm.ignore m,Nat.lt_irrefl] at v
  rfl

theorem stays {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    {s : Six} {y : Bits d} {i : Fin d} (p : Trigger W g E e s y i) :
    Trigger W g E e s (twiceRead e (W s) y) i := by
  simpa only [Trigger,left] using p

theorem gain {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    {s : Six} {y : Bits d} (p : Earn W g E e s y) :
    Earn W g E e s (twiceRead e (W s) y) := by
  simpa only [Earn,upperBill,lowerBill,left,right] using p

end Ternary.PriceBlock
