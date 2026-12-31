import Ternary.MaskCornerHigh

/-! The two occurrences covering the reference word pay a reserve. -/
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
noncomputable def reserve (L : List (Box d)) (e : Colors d) :=
  (L.map (high e)).sum

theorem paid {e : Colors d} {b : Box d} (p : hit b (input e)=1) : high e b=1 := by
  apply ite_eq_left
  intro i u
  have q : word b i=e i := of_decide_eq_true u
  rw [←(Snowjay.full_iff b e).mp p]
  simp [observe,q]

theorem guaranteed {L : List (Box d)} (h : Double L) (e : Colors d) : 2≤reserve L e := by
  rw [←h (input e)]
  clear h
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    change hit b (input e)+tally L (input e) ≤ high e b+reserve L e
    apply Nat.add_le_add _ ih
    rcases Snowjay.binary b (input e) with u|u
    · rw [u];exact Nat.zero_le _
    rw [paid u,u];exact Nat.le_refl _

end Ternary.MaskCorner
