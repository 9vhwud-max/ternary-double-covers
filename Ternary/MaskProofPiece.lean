import Ternary.MaskProofTotal

/-! Total contribution of a single occurrence. -/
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
noncomputable def piece (e : Colors d) (b : Box d) (M y z : Bits d) := charge e M y z b

theorem sum_mass (f g : Bits d → Bits d → Bits d → Nat) :
    mass (fun M y z => f M y z+g M y z)=mass f+mass g := by
  simp only [mass,Marshjay.add,add]

theorem amount (e : Colors d) (b : Box d) : mass (piece e b)=2^d := by
  unfold mass total
  have c (M : Bits d) (p : M≠mask e b) :
      area (fun y => area (piece e b M y))=0 := by
    have u : piece e b M=fun _ _ => 0 :=
      funext fun _ => funext fun _ => ite_eq_right (Ne.symm p)
    simp only [u,Marshjay.const,Nat.mul_zero]
  rw [MaskTally.singleton c]
  have u : piece e b (mask e b)=fun y => trace e (mask e b) y b :=
    funext fun _ => funext fun _ => ite_eq_left rfl
  rw [u,MaskBill.full]

end Ternary.MaskProof
