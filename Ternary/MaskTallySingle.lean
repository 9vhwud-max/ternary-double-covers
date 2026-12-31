import Ternary.MaskBlockWitness

/-! A box is charged on precisely its own mask. -/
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
theorem singleton {f : Bits d → Nat} {M : Bits d} (p : ∀ x, x≠M → f x=0) :
    area f=f M := by
  have m : f=fun x => f M*Sunjay.dotAt M x := by
    funext x
    by_cases a : x=M
    · subst x
      rw [Sunjay.lit,Nat.mul_one]
    rw [Sunjay.dark a,p x a,Nat.mul_zero]
  calc
    area f = area (fun x => f M*Sunjay.dotAt M x) := congrArg area m
    _ = f M := by rw [Marshjay.mul,Sunjay.beam,Nat.mul_one]

theorem one (b : Box d) (e : Colors d) (y z : Bits d) :
    area (fun M => charge e M y z b)=trace e (mask e b) y b z := by
  have q (M) (p : M≠mask e b) : charge e M y z b=0 := ite_eq_right (Ne.symm p)
  rw [singleton q,charge,ite_eq_left rfl]

end Ternary.MaskTally
