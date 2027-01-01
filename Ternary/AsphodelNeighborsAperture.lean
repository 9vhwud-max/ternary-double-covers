import Ternary.AsphodelStepContainment

/-! Two three-coordinate bills. -/
namespace Ternary.AsphodelNeighbors
open Cycle Lift
set_option maxHeartbeats 15590000
set_option maxRecDepth 15596

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
theorem clear_bill (h : Double L) (s : sweep [i,j,l] (storm L) v=0) :
    Clear L v i j l := by
  intro w hw
  have hu : storm L w ≤ sweep [i,j,l] (storm L) v := resample hw _
  have hr : countAt L w%2=0 := even_units h w
  have hz : storm L w=0 := by omega
  unfold storm at hz
  split at hz <;> omega

theorem unused (p : Ray L (child z k t) z i k) :
    ∃ m, m≠t ∧ axis z k≠some m := by
  obtain ⟨x,hx⟩ := letter (tick_live p.end_tick)
  obtain ⟨m,mt,mx⟩ := last_ink (not_start p hx)
  exact ⟨m,mt,by rw [hx]; simp [mx.symm]⟩

end Ternary.AsphodelNeighbors
