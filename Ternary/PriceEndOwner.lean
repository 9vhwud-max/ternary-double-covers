import Ternary.PriceTermRigid

/-! An active rare decrease charges a single occurrence. -/
namespace Ternary.PriceEnd
open Cycle Lift
set_option maxHeartbeats 8650000
set_option maxRecDepth 8656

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
theorem slot_le {W : Atlas d} {g : Tables d} {x : Colors d} {s : Six} {i : Fin d}
    (h : Exact W g) (p : Drop W g x s i) (t : Six) :
    side W g x i true t=0 ∧ side W g x i false t≤1 := by
  obtain ⟨a,b⟩ := rigid h p (W t i)
  have m : side W g x i true t≤group W g x i true (W t i) :=
    PriceOrigin.member _ _ t
  have r : side W g x i false t≤group W g x i false (W t i) :=
    PriceOrigin.member _ _ t
  omega

theorem owner {W : Atlas d} {g : Tables d} {x : Colors d} {s : Six} {i : Fin d}
    (h : Exact W g) (p : Drop W g x s i) (q : x i≠W s i) :
    live W g x s=1 := by
  have k := slot_le h p s
  have m := p.2
  have a := PriceTerm.read W g x i s (x i)
  rw [same] at a
  simp only [q,decide_false] at a
  omega

theorem stable {W : Atlas d} {g : Tables d} {x : Colors d} {s : Six} {i j : Fin d}
    (p : Drop W g x s i) (a : x j≠W s j) {b : Hue} (c : b≠W s j) :
    Drop W g (put x j b) s i := by
  have k : observe (W s) (put x j b)=observe (W s) x := by
    rw [see_edit]
    have z : decide (b=W s j)=observe (W s) x j := by simp [observe,a,c]
    rw [z,same]
  exact ⟨p.1,by simpa only [side,k] using p.2⟩

end Ternary.PriceEnd
