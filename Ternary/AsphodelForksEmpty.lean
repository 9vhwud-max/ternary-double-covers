import Ternary.AsphodelBucketCodegree

/-! Active columns have no incoming rows. -/
namespace Ternary.AsphodelForks
open Cycle Lift
set_option maxHeartbeats 16780000
set_option maxRecDepth 16786

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
noncomputable def fans (L : List (Box d)) (z : Window d) (i : Fin d) :=
  sumI (fun k => arrival L i k z)

theorem meet_bound (L : List (Box d)) (z : Window d) (i j : Fin d) :
    meetRows L z i j≤fans L z i := by
  apply sumI_mono
  intro k
  have t := Nat.mul_le_mul_left (arrival L i k z) (bit (Rise L z j k))
  rw [Nat.mul_one] at t
  exact t

theorem active_empty (g : Upright L) (p : live L z i=1) :
    fans L z i=0 := by
  have h := from_live g p
  have n (k : Fin d) : arrival L i k z=0 := no (fun s : Rise L z i k => s.rest h.odd)
  rw [fans,funext n,sumI_zero]

theorem idle_empty (g : Upright L) (p : countAt L z<2) (i : Fin d) :
    fans L z i=0 := by
  have n (k : Fin d) : arrival L i k z=0 := by
    apply no; intro s
    have w := On.full g s.row
    omega
  rw [fans,funext n,sumI_zero]

end Ternary.AsphodelForks
