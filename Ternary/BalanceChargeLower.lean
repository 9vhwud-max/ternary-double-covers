import Ternary.BalanceChargeAggregate

/-! Each exterior sampling costs at least three halves. -/
namespace Ternary.BalanceCharge
open Cycle Lift
set_option maxHeartbeats 8160000
set_option maxRecDepth 8166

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
open BalanceWeight (mix Outside faces)
open BalanceFloor (chosen)
theorem lower {W : Atlas d} {g : Tables d} {E : Bits d} (c : Exact W g)
    (v : Outside W E) (e : Colors d) :
    3*2^d≤2*bill (projected W g E e) := by
  have t := mono (fun _ => 3*2^d) (fun x => 2*bill (faces W g E (sample e x)))
    (fun _ => BalanceWeight.fixed_cost c v _)
  rw [Marshjay.const,Marshjay.mul,charge,Nat.mul_left_comm 2 (2^d)] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos d)

theorem both {W : Atlas d} {g : Tables d} {E : Bits d} (c : Exact W g)
    (v : Outside W E) (e r : Colors d) :
    3*2^d≤bill (projected W g E e)+bill (projected W g E r) := by
  have a := lower c v e
  have b := lower c v r
  omega

end Ternary.BalanceCharge
