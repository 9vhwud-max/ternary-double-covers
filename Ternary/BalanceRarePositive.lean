import Ternary.BalanceRareOdd

/-! Every affine two-mark system has a positive complementary bill. -/
namespace Ternary.BalanceRare
open Cycle Lift
set_option maxHeartbeats 8240000
set_option maxRecDepth 8246

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
open BalanceEdges (term coeff above high high_same)
open BalanceLift (Exhausted line fee)
open BalanceHalf (halfLine even)
theorem positive {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (m : Valid E e r) (p : Affine W g E e r) :
    0<bill (reserve W g E e r) := by
  apply Nat.lt_of_not_le
  intro k
  apply impossible c m p
  intro s x
  have a := Juniperjay.at_point (reserve W g E e r s) x
  change reserve W g E e r s x=0
  have b : area (reserve W g E e r s)≤bill (reserve W g E e r) := by
    rcases six_cases s with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bill,sum6] <;> omega
  omega

theorem strict {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (v : Outside W E) (m : Valid E e r) (p : Affine W g E e r) :
    2^d<bill g := by
  have q := BalanceSupport.inequality c v m p
  have r1 := positive c m p
  omega

end Ternary.BalanceRare
