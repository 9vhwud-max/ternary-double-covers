import Ternary.MaskPowerThin

/-! A two-endpoint estimate for thin masks. -/
namespace Ternary.MaskPower
open Cycle Lift
set_option maxHeartbeats 8870000
set_option maxRecDepth 8876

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
theorem thin {M : Bits d} {h : Bits d → Nat} (a : Reads M h) (p : ¬ Wide M) :
    2^d*h bot+area (save M h)≤2*area h := by
  have z := Marshjay.mono _ _ (price_pair p a)
  rw [Marshjay.add,Marshjay.add,Marshjay.const,translate,
    Marshjay.mul,Marshjay.add,translate] at z
  rw [Nat.mul_left_comm] at z
  omega

end Ternary.MaskPower
