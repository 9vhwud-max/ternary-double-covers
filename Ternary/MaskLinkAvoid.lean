import Ternary.MaskListStrict

/-! Matched labels at the avoided point require actual pair sides. -/
namespace Ternary.MaskLink
open Cycle Lift
set_option maxHeartbeats 8960000
set_option maxRecDepth 8966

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
open MaskWord (expense)
open Amberwing (tag)
open Suncrest (Full old lookup label source)
open Chart (restrictList shrink)
theorem avoid {b : Box d} {e x : Colors d}
    (p : hit b (input x)=1) (i : Fin d) (n : x i≠e i)
    (a : word b i=e i) : coord b i=Side.omitOne (e i) := by
  have h : decide (x i=word b i)=form b i :=
    congrFun ((Snowjay.full_iff b x).mp p) i
  rw [a] at h
  have m : Snowjay.bit (coord b i)=false := h.symm.trans (decide_eq_false n)
  unfold word at a
  cases z : coord b i with
  | one v => simp [z,Snowjay.bit] at m
  | omitOne v =>
    have t : v=e i := by simpa [z,Amberwing.tag] using a
    rw [t]

theorem external {b : Box d} {e : Colors d} {M y : Bits d} (p : Seen e M y b)
    (i : Fin d) (n : M i=false) (e0 : word b i=e i) :
    coord b i=Side.omitOne (e i) := by
  obtain ⟨z,u,h⟩ := p
  exact avoid (e:=e) h i (by simp [frame,project,n,away]) e0

end Ternary.MaskLink
