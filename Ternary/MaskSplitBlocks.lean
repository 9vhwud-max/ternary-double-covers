import Ternary.MaskStrictBonus

/-! Equal or disjoint projected masks suffice. -/
namespace Ternary.MaskSplit
open Cycle Lift
set_option maxHeartbeats 8990000
set_option maxRecDepth 8996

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
def Blocks (L : List (Box d)) (e : Colors d) :=
  ∀ b∈L, ∀ c∈L, ∀ i, Full L i → word b i=e i → word c i=e i →
    ∀ j, Full L j → word b j=e j → word c j=e j

theorem linked {L : List (Box d)} {e : Colors d} (t : Blocks L e) : Linked L e := by
  intro b p c q i l j f _ v _ u w _
  have m : word b i=e i := by rw [word,u]; rfl
  have n : word c i=e i := by rw [word,w]; rfl
  exact ⟨fun z => t b p c q i f m n j v (by rw [word,z]; rfl),
    fun z => t c q b p i f n m j v (by rw [word,z]; rfl)⟩

theorem surplus {L : List (Box d)} {e : Colors d} (a : Blocks L e) (h : Double L)
    {s : Selection d} (t : free L s) : 2^d+2^number s≤L.length :=
  MaskStrict.surplus (linked a) h t

end Ternary.MaskSplit
