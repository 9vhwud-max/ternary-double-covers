import Ternary.MaskLineBudget

/-! Jointly controlled competitors force the owner rule. -/
namespace Ternary.MaskLine
open Cycle Lift
set_option maxHeartbeats 8850000
set_option maxRecDepth 8856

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
theorem keep {L : List (Box d)} {e : Colors d} {M y : Bits d} (p : Guard L e M y) :
    Steady (rest L e M y) := by
  classical
  induction L with
  | nil => exact MaskAim.zero
  | cons b L ih =>
    have w := ih (fun t a => p _ (List.mem_cons_of_mem _ a))
    by_cases a : mask e b=M
    · have r : rest (b::L) e M y=rest L e M y := by
        funext z
        simp [rest,a]
      rwa [r]
    have r : rest (b::L) e M y=fun z => score e M y b z+rest L e M y z := by
      funext z
      simp [rest,a]
    rw [r]
    exact MaskAim.plus (MaskSource.outsider (p b (List.mem_cons_self ..) a)) w

theorem gate {L : List (Box d)} {e : Colors d} {M y : Bits d} (h : Double L)
    (p : Guard L e M y) : Rule (price L e M y) := by
  apply MaskChart.gate (Nat.two_pow_pos d) _ (keep p)
  intro z
  rw [all]
  simp only [h _,Marshjay.const,Nat.mul_comm 2]

end Ternary.MaskLine
