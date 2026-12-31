import Ternary.MaskWordAccount

/-! A simultaneous obstruction for every reference word. -/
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
theorem debt {L : List (Box d)} (h : Double L) (e : Colors d) (a : L.length≤2^d) :
    reserve L e+2*(2^d-L.length)≤expense L e ∧ 2≤expense L e := by
  have t := account h e
  have m := MaskCorner.guaranteed h e
  omega

theorem strict {L : List (Box d)} (h : Double L) {e : Colors d}
    (t : expense L e<reserve L e) : 2^d<L.length := by
  have b := account h e
  omega

end Ternary.MaskWord
