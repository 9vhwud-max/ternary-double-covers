import Ternary.MaskSourceGuard

/-! The owner charge is independent of all internal alternatives. -/
namespace Ternary.MaskSource
open Cycle Lift
set_option maxHeartbeats 8840000
set_option maxRecDepth 8846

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
theorem owner {e : Colors d} {M : Bits d} {b : Box d} (p : mask e b=M)
    (y z u : Bits d) : hit b (input (frame e M y z u))=trace e M y b z := by
  have k : observe (word b) (frame e M y z u)=observe (word b) (frame e M y z bot) := by
    funext i
    cases m : M i
    · simp [observe,frame,project,m]
    have w : word b i=e i := of_decide_eq_true ((congrFun p i).trans m)
    cases c : z i <;> simp [observe,frame,project,m,c,w,away]
  rw [trace,←Snowjay.works,←Snowjay.works,k]

theorem own_score {e : Colors d} {M : Bits d} {b : Box d} (p : mask e b=M)
    (y z : Bits d) : score e M y b z=2^d*trace e M y b z := by
  unfold score
  simp only [owner p,Marshjay.const]

end Ternary.MaskSource
