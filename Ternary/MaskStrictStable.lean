import Ternary.MaskChoiceHereditary

/-! Strictness on the full core and heredity of a linked reference. -/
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
theorem stable : Lifts (fun n (L : List (Box n)) => ∃ e, Linked L e) := by
  constructor
  · rintro n L ⟨e,p⟩ h f
    exact MaskList.strict h (MaskLink.safe p f)
  rintro n L ⟨e,p⟩ i _ x
  exact ⟨_,MaskChoice.hereditary p i x⟩

end Ternary.MaskStrict
