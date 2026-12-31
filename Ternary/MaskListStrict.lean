import Ternary.MaskListClash

/-! A strict bound from a single admissible reference word. -/
namespace Ternary.MaskList
open Cycle Lift
set_option maxHeartbeats 8950000
set_option maxRecDepth 8956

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
theorem reserve_bound {L : List (Box d)} {e : Colors d} (h : Double L) (a : Safe L e) :
    2*2^d+reserve L e≤2*L.length := by
  have z : expense L e=0 := by
    have k : loss L e=fun _ _ => 0 := funext fun _ => funext fun _ => free a _ _
    simp [expense,total,k,Marshjay.const]
  simpa only [z,Nat.add_zero] using MaskWord.account h e

theorem strict {L : List (Box d)} {e : Colors d} (h : Double L) (a : Safe L e) :
    2^d<L.length := by
  have m := reserve_bound h a
  have n := MaskCorner.guaranteed h e
  omega

theorem necessary {L : List (Box d)} (h : Double L) (a : L.length≤2^d)
    (e : Colors d) : ∃ b∈L, ∃ c∈L, Clash e b c := by
  apply Classical.byContradiction
  intro n
  exact Nat.not_lt_of_le a (strict h (e:=e) fun b v c w p => n ⟨b,v,c,w,p⟩)

end Ternary.MaskList
