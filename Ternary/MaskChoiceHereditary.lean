import Ternary.MaskChoiceInjection

/-! The three-coordinate condition persists on all sections. -/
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
theorem hereditary {L : List (Box (d+1))} {e : Colors (d+1)} (m : Linked L e)
    (a : Fin (d+1)) (x : Hue) : Linked (restrictList L a x) (TagCore.cut e a) := by
  intro b p c q i l j f g h t u v w
  obtain ⟨B,p0,rfl⟩ := source p
  obtain ⟨C,q0,rfl⟩ := source q
  simp only [lookup,TagCore.cut] at u v w ⊢
  exact m B p0 C q0 _ _ _ (Suncrest.lift f) (Suncrest.lift g)
    (Suncrest.lift h) (inject t) u v w

end Ternary.MaskChoice
