import Ternary.IberisDriftImbalance

/-! A common window couples the ranks of any two owners. -/
namespace Ternary.IberisDrift
open Cycle Lift
set_option maxHeartbeats 18780000
set_option maxRecDepth 18786

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
open IberisStars
theorem two (b : vol x B=1) (c : vol x C=1) (p : energy true B x≤L^2)
    (q : energy true C x≤L^2) :
    pairs C≤pairs B+2*L ∧ loss C B≤loss B C+2*L := by
  have i := regular b p
  have j := regular c q
  have := all_sides B
  have := all_sides C
  have := change B C
  omega

end Ternary.IberisDrift
