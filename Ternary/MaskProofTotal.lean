import Ternary.MaskCornerReserve

/-! Two nested Boolean sums and their monotonicity. -/
namespace Ternary.MaskProof
open Cycle Lift
set_option maxHeartbeats 8920000
set_option maxRecDepth 8926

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
def total (f : Bits d → Bits d → Nat) := area (fun M => area (f M))

def mass (g : Bits d → Bits d → Bits d → Nat) :=
  total (fun M y => area (g M y))

theorem add (f g : Bits d → Bits d → Nat) :
    total (fun M y => f M y+g M y)=total f+total g := by
  simp only [total,Marshjay.add]

theorem mul (c : Nat) (f : Bits d → Bits d → Nat) :
    total (fun M y => c*f M y)=c*total f := by
  simp only [total,Marshjay.mul]

theorem mono (f g : Bits d → Bits d → Nat) (h : ∀ M y, f M y≤g M y) :
    total f≤total g :=
  Marshjay.mono _ _ fun M => Marshjay.mono _ _ (h M)

end Ternary.MaskProof
