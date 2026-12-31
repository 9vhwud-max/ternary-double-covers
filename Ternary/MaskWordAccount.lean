import Ternary.MaskShiftSum

/-! Count all actual boxes, retaining the exposed-mask costs. -/
namespace Ternary.MaskWord
open Cycle Lift
set_option maxHeartbeats 8940000
set_option maxRecDepth 8946

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSpot (prod)
open MaskSlope (frame score project)
open MaskSource (mask trace Seen Guard)
open MaskLine (price charge)
open MaskForce (save Reads)
open MaskPower (Wide)
open MaskBlock (loss)
open MaskCorner (high reserve)
open MaskProof (total mass piece)
noncomputable def expense (L : List (Box d)) (e : Colors d) :=
  total (loss L e)

theorem account {L : List (Box d)} (h : Double L) (e : Colors d) :
    2*2^d+reserve L e≤2*L.length+expense L e := by
  have u := MaskProof.mono _ _ (MaskBlock.bound h e)
  rw [MaskProof.add,MaskProof.mul,MaskProof.add,MaskProof.mul,MaskProof.mul] at u
  change 2^d*total (fun M y => price L e M y bot)+mass (MaskShift.saved L e)≤
    2*mass (price L e)+2^d*expense L e at u
  rw [MaskShift.remaining,MaskShift.bill] at u
  have k : total (fun M y => price L e M y bot)=2^d*2 := MaskTally.initial h e
  rw [k,Nat.mul_comm (2^d) 2,Nat.mul_left_comm 2 (2^d) L.length,
    ←Nat.mul_add,←Nat.mul_add] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos d)

end Ternary.MaskWord
