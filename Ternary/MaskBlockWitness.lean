import Ternary.MaskBlockLoss

/-! A positive low price requires an actual hitting occurrence. -/
namespace Ternary.MaskBlock
open Cycle Lift
set_option maxHeartbeats 8880000
set_option maxRecDepth 8886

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
theorem low {b : Box d} {e : Colors d} {M : Bits d} (p : mask e b=M)
    (y : Bits d) : trace e M y b bot=hit b (input (sample e y)) := by
  have a : frame e M y bot y=sample e y := by
    funext i
    cases h : M i <;> simp [frame,project,h,bot,sample]
  rw [←a,MaskSource.owner p]

theorem origin {L : List (Box d)} {e : Colors d} {M y : Bits d}
    (a : 0<price L e M y bot) :
    ∃ b∈L, mask e b=M ∧ hit b (input (sample e y))=1 := by
  classical
  induction L with
  | nil => simp [price] at a
  | cons b L ih =>
    change 0<charge e M y bot b+price L e M y bot at a
    by_cases p : 0<price L e M y bot
    · obtain ⟨c,m,k,u⟩ := ih p
      exact ⟨c,List.mem_cons_of_mem _ m,k,u⟩
    by_cases z : mask e b=M
    · rw [charge,ite_eq_left z,low z] at a
      exact ⟨b,List.mem_cons_self ..,z,(Snowjay.binary _ _).resolve_left (by omega)⟩
    rw [charge,ite_eq_right z] at a
    omega

end Ternary.MaskBlock
