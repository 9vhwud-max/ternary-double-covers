import Ternary.PriceEndOwner

/-! All three points of the triggered line have pure complementary charges. -/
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
structure Clean (w : Six → Hue) (a : Hue) (f : Six → Nat) : Prop where
  off : ∀ s, 0<f s → w s≠a
  pick : ∀ b, b≠a → ∃ t, w t=b ∧ 0<f t

theorem clean {W : Atlas d} {g : Tables d} {x : Colors d} {s : Six} {i : Fin d}
    (h : Exact W g) (p : Drop W g x s i) (a : Hue) :
    Clean (fun t => W t i) a (live W g (put x i a)) := by
  constructor
  · intro t k e
    rw [PriceTerm.read] at k
    change W t i=a at e
    have m := (slot_le h p t).1
    simp only [e,decide_true,m,Nat.lt_irrefl] at k
  intro b n
  obtain ⟨t,m,z⟩ := PriceOrigin.active (rigid h p b).1
  refine ⟨t,m,?_⟩
  change W t i=b at m
  rw [PriceTerm.read]
  simp only [m,Ne.symm n,decide_false,z,Nat.zero_lt_one]

theorem here {W : Atlas d} {g : Tables d} {x : Colors d} {s : Six} {i : Fin d}
    (h : Exact W g) (p : Drop W g x s i) :
    Clean (fun t => W t i) (x i) (live W g x) := by
  simpa only [same] using clean h p (x i)

end Ternary.PriceEnd
