import Ternary.MaskTallyPoint

/-! Diagonalize the two Boolean inputs by a translation. -/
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
def phase (e : Colors d) (b : Box d) (z : Bits d) : Bits d :=
  fun i => if mask e b i then z i else decide (alt (e i) false=word b i)

theorem reads (e : Colors d) (b : Box d) (y z : Bits d) :
    observe (word b) (frame e (mask e b) y (shift y z) bot)=shift (phase e b z) y := by
  funext i
  cases a : mask e b i
  · have u := Reedjay.rule (word b i) (e i) (y i)
    change decide (word b i=e i)=false at a
    simpa only [observe,frame,phase,project,mask,special,a,shift,Bool.false_eq_true,
      ite_false] using u
  have v : word b i=e i := of_decide_eq_true a
  cases g : y i <;> cases t : z i <;> simp [phase,observe,frame,project,a,shift,g,t,v,away]

end Ternary.MaskBill
