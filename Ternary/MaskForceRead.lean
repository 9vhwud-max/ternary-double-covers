import Ternary.MaskLineGuard

/-! The charge depends only on the actual mask. -/
namespace Ternary.MaskForce
open Cycle Lift
set_option maxHeartbeats 8860000
set_option maxRecDepth 8866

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
def Reads (M : Bits d) (h : Bits d → Nat) :=
  ∀ x y, (∀ i, M i=true → x i=y i) → h x=h y

noncomputable def save (M : Bits d) (h : Bits d → Nat) (z : Bits d) := by
  classical
  exact if Sub M z then h z else 0

theorem reads (L : List (Box d)) (e : Colors d) (M y : Bits d) :
    Reads M (price L e M y) := by
  intro x z p
  have v : frame e M y x bot=frame e M y z bot := by
    funext j
    cases u : M j
    · simp [frame,project,u]
    simp [frame,project,u,p j u]
  have u : charge e M y x=charge e M y z := by
    funext b
    simp only [charge,trace,v]
  rw [price,price,u]

end Ternary.MaskForce
