import Ternary.MaskForceRead

/-! The all-marked face is a valid reserve. -/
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
theorem pay (M : Bits d) (h : Bits d → Nat) (x) : save M h x≤h x := by
  unfold save
  split <;> omega

theorem watch {M : Bits d} {h : Bits d → Nat} (a : Reads M h) : Watch h (save M h) := by
  refine ⟨pay _ _,?_⟩
  intro x i _ m n y r
  have p : M i=true := by
    cases v : M i
    · have w : h x=h (put x i true) := by
        apply a
        intro j u
        have k : j≠i := by intro t; subst j; rw [u] at v; contradiction
        simp [put,k]
      omega
    rfl
  exact ite_eq_right (fun t : Sub M y => Bool.false_ne_true (r.symm.trans (t i p)))

end Ternary.MaskForce
