import Ternary.MaskTallySingle

/-! The initial charges recover two copies of the Boolean volume. -/
namespace Ternary.MaskTally
open Cycle Lift
set_option maxHeartbeats 8890000
set_option maxRecDepth 8896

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
theorem point (L : List (Box d)) (e : Colors d) (y : Bits d) :
    area (fun M => price L e M y bot)=tally L (input (sample e y)) := by
  induction L with
  | nil => simp [price,Marshjay.const,tally]
  | cons b L ih =>
    change area (fun M => charge e M y bot b+price L e M y bot)=_
    rw [Marshjay.add,ih,one,MaskBlock.low rfl]
    rfl

theorem initial {L : List (Box d)} (h : Double L) (e : Colors d) :
    area (fun M => area (fun y => price L e M y bot))=2^d*2 := by
  rw [commute]
  simp only [point,h _,Marshjay.const]

end Ternary.MaskTally
