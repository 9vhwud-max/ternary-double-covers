import Ternary.PriceBoundLift

/-! Two Boolean triggers force a rich alternative letter. -/
namespace Ternary.PriceBound
open Cycle Lift
set_option maxHeartbeats 8700000
set_option maxRecDepth 8706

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
open PriceBlock (Earn Trigger twiceRead)
open TagSymmetry (Solo)
open PriceOrigin (bank)
open PriceTerm (group live side Drop rigid)

theorem pair {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    {s t : Six} {y : Bits d} {i j : Fin d} (h : Exact W g) (u : Sparse W E e)
    (p : Trigger W g E e s y i) (q : Trigger W g E e t y j) (m : s≠t) :
    PriceBalance.Crowded (fun v => W v i) s (sample e y i) := by
  have n : i≠j := by
    intro a
    subst j
    exact m (u i p.1 s t (of_decide_eq_true p.2.1) (of_decide_eq_true q.2.1))
  obtain ⟨r,z⟩ := TagSplit.avoid (W s) (W t)
  have di := drop u p (r:=r) fun k => (z k).1
  have dj := drop u q (r:=r) fun k => (z k).2
  have a : mix E (sample e y) r i=sample e y i := by simp [mix,p.1]
  have b : mix E (sample e y) r j=sample e y j := by simp [mix,q.1]
  have c := PriceBalance.crowded (PriceMap.actual h n m di dj
    (by rw [a]; exact away_at p) (by rw [b]; exact away_at q))
  rwa [a] at c

end Ternary.PriceBound
