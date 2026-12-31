import Ternary.MaskWordDebt

/-! Identify the pair of actual occurrences required by any fee. -/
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
def Clash (e : Colors d) (b c : Box d) :=
  Wide (mask e b) ∧ mask e c≠mask e b ∧
    (∃ i, mask e b i=true ∧ coord c i=Side.one (e i)) ∧
    ∃ y, hit b (input (sample e y))=1 ∧ Seen e (mask e b) y c

def Safe (L : List (Box d)) (e : Colors d) :=
  ∀ b∈L, ∀ c∈L, ¬ Clash e b c

theorem free {L : List (Box d)} {e : Colors d} (a : Safe L e) (M y) :
    loss L e M y=0 := by
  unfold loss
  split
  · rename_i u
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨b,m,p,w⟩ := MaskBlock.origin h
    subst M
    apply False.elim
    apply u.2
    intro c n k q i g r
    exact a b m c n ⟨u.1,k,⟨i,g,r⟩,y,w,q⟩
  rfl

end Ternary.MaskList
