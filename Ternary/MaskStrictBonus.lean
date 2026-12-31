import Ternary.MaskStrictStable

/-! A surplus for arbitrarily many full-column words under the link rule. -/
namespace Ternary.MaskStrict
open Cycle Lift
set_option maxHeartbeats 8980000
set_option maxRecDepth 8986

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
open TagLift (Lifts Selection promote free)
open TagCrowd (number)
theorem surplus {L : List (Box d)} {e : Colors d} (a : Linked L e) (h : Double L)
    {s : Selection d} (t : free L s) : 2^d+2^number s≤L.length := by
  rw [←TagCrowd.binary]
  exact promote stable ⟨e,a⟩ h s t

theorem strict {L : List (Box d)} {e : Colors d} (a : Linked L e) (h : Double L) :
    2^d<L.length := by
  let s : Selection d := fun _ => false
  have z := promote stable ⟨e,a⟩ h s (by intro i m; cases m)
  rw [TagLift.none_set s (fun _ => Bool.false_ne_true)] at z
  exact z

end Ternary.MaskStrict
