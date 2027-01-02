import Ternary.IberisStarsRank

/-! The energy bounds the deviation of twice the star count. -/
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
theorem imbalance {a b : Nat} (p : gap a b≤L^2) :
    a≤b+L ∧ b≤a+L := by
  have u : a-b≤L := by
    apply Nat.le_of_not_gt
    intro e
    have i := Nat.pow_lt_pow_left e (by decide : 2≠0)
    unfold gap at p
    omega
  have w : b-a≤L := by
    apply Nat.le_of_not_gt
    intro e
    have i := Nat.pow_lt_pow_left e (by decide : 2≠0)
    unfold gap at p
    omega
  omega

theorem regular (u : vol x B=1) (p : energy true B x≤L^2) :
    2*stars x≤singles B+L ∧ singles B≤2*stars x+L := by
  have i := rank u
  have e := imbalance p
  simp only [Bool.not_true] at e
  omega

end Ternary.IberisDrift
