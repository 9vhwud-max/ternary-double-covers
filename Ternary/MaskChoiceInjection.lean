import Ternary.MaskLinkLinked

/-! Surviving coordinates have distinct preimages. -/
namespace Ternary.MaskChoice
open Cycle Lift
set_option maxHeartbeats 8970000
set_option maxRecDepth 8976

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
open MaskLink (Transport Linked)
theorem inject {i : Fin (d+1)} {j k : Fin d} (p : j≠k) : old i j≠old i k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      intro e
      exact p (Fin.succ_inj.mp e)
    | succ u =>
      cases j using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero => exact (p rfl).elim
        | succ t => exact Ne.symm (Fin.succ_ne_zero _)
      | succ v =>
        cases k using Fin.cases with
        | zero => exact Fin.succ_ne_zero _
        | succ w =>
          intro h
          exact ih (i:=u) (j:=v) (k:=w) (fun q => p (congrArg Fin.succ q))
            (Fin.succ_inj.mp h)

end Ternary.MaskChoice
