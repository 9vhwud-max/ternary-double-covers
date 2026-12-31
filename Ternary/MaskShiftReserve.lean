import Ternary.MaskProofPiece

/-! Payment on the upper face for one occurrence. -/
namespace Ternary.MaskShift
open Cycle Lift
set_option maxHeartbeats 8930000
set_option maxRecDepth 8936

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
noncomputable def last (e : Colors d) (b : Box d) (M y : Bits d) := save M (piece e b M y)

theorem share (e : Colors d) (b : Box d) (M y z : Bits d) :
    last e b M y z=high e b*piece e b M y z := by
  by_cases h : mask e b=M
  · subst M
    have k : piece e b (mask e b) y=trace e (mask e b) y b :=
      funext fun _ => ite_eq_left rfl
    rw [last,k,MaskCorner.share]
  have k : piece e b M y=fun _ => 0 := funext fun _ => ite_eq_right h
  simp [last,k,save]

theorem top_mass (e : Colors d) (b : Box d) : mass (last e b)=2^d*high e b := by
  have k : last e b=fun M y z => high e b*piece e b M y z :=
    funext fun _ => funext fun _ => funext fun _ => share _ _ _ _ _
  calc
    mass (last e b) = high e b*mass (piece e b) := by
      simp only [k,mass,MaskProof.mul,Marshjay.mul]
    _ = _ := by rw [MaskProof.amount,Nat.mul_comm]

end Ternary.MaskShift
