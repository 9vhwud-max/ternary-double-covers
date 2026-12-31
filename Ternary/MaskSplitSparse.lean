import Ternary.MaskSplitBlocks

/-! One isolated projected word per column suffices without a slot cap. -/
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
def Sparse (L : List (Box d)) (e : Colors d) :=
  ∀ i, Full L i → ∀ b∈L, ∀ c∈L, word b i=e i → word c i=e i →
    TagCore.Matches L (word b) (word c)

theorem blocks {L : List (Box d)} {e : Colors d} (a : Sparse L e) : Blocks L e :=
  fun b p c q i f m n j v z => (a i f b p c q m n j v).symm.trans z

theorem sparse {L : List (Box d)} {e : Colors d} (a : Sparse L e) (h : Double L)
    {s : Selection d} (t : free L s) : 2^d+2^number s≤L.length :=
  surplus (blocks a) h t

end Ternary.MaskSplit
