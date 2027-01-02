import Ternary.IberisStarsReading

/-! A marked box also determines the complementary endpoint count. -/
namespace Ternary.IberisStars
open Cycle Lift
set_option maxHeartbeats 18770000
set_option maxRecDepth 18776

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
theorem rank (u : vol x B=1) :
    degree true B x=stars x ∧ stars x+degree false B x=singles B := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change overlap x.1 B.1*vol x.2 B.2=1 at u
    obtain ⟨e,o⟩ := unitProduct _ _ |>.mp u
    have w := side _ _ e
    have t := ih o
    rw [degree,degree,stars,singles]
    omega

end Ternary.IberisStars
