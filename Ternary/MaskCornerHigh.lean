import Ternary.MaskBillFull

/-! Which boxes can be charged on the upper face. -/
namespace Ternary.MaskCorner
open Cycle Lift
set_option maxHeartbeats 8910000
set_option maxRecDepth 8916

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
noncomputable def high (e : Colors d) (b : Box d) : Nat := by
  classical
  exact if Sub (mask e b) (form b) then 1 else 0

theorem active {e : Colors d} {b : Box d} {y z : Bits d}
    (a : trace e (mask e b) y b z=1) (i : Fin d) (u : mask e b i=true) :
    form b i=z i := by
  have v := congrFun ((Snowjay.full_iff _ _).mp a) i
  have k : word b i=e i := of_decide_eq_true u
  rw [←v]
  cases m : z i <;> simp [observe,frame,project,m,u,k,away]

theorem share (e : Colors d) (b : Box d) (y z : Bits d) :
    save (mask e b) (trace e (mask e b) y b) z=
      high e b*trace e (mask e b) y b z := by
  classical
  have m : trace e (mask e b) y b z=0 ∨ trace e (mask e b) y b z=1 :=
    Snowjay.binary _ _
  rcases m with m|m
  · simp [save,m]
  have v : Sub (mask e b) (form b) ↔ Sub (mask e b) z := by
    constructor
    · exact fun p i q => (active m i q).symm.trans (p i q)
    exact fun p i q => (active m i q).trans (p i q)
  simp [save,high,v,m]

end Ternary.MaskCorner
