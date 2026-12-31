import Ternary.MaskBillRead

/-! The lifted cost of every box is one Boolean volume. -/
namespace Ternary.MaskBill
open Cycle Lift
set_option maxHeartbeats 8900000
set_option maxRecDepth 8906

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
theorem one (e : Colors d) (b : Box d) (z : Bits d) :
    area (fun y => trace e (mask e b) y b (shift y z))=1 := by
  simp only [trace,←Snowjay.works,reads]
  rw [translate,Sunjay.beam]

theorem full (e : Colors d) (b : Box d) :
    area (fun y => area (fun z => trace e (mask e b) y b z))=2^d := by
  have r (y) :
      area (fun z => trace e (mask e b) y b z)=area (fun z => trace e (mask e b) y b (shift y z)) :=
    (translate y (trace e (mask e b) y b)).symm
  rw [funext r,commute]
  simp only [one,Marshjay.const,Nat.mul_one]

end Ternary.MaskBill
