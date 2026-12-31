import Ternary.MaskFreeWitness

/-! Control a wide footprint regardless of the number of marked axes. -/
namespace Ternary.MaskFree
open Cycle Lift
set_option maxHeartbeats 9070000
set_option maxRecDepth 9076

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
theorem vertex {L : List (Box d)} (h : Double L) {e : Colors d} {b : Box d}
    (m : b∈L) (w : Wide (mask e b)) (y : Bits d) :
    base e y b≤gather L (fun c => witness e b c y)+row L e b y := by
  have v : base e y b=0 ∨ base e y b=1 := MaskShare.bit _ _
  rcases v with p|p
  · rw [p]; exact Nat.zero_le _
  by_cases z : row L e b y=0
  · obtain ⟨c,n,k,t⟩ := MaskRule.force h m p w z
    have g := MaskWeight.minor L (fun c => witness e b c y) n
    have j : witness e b c y=1 := ite_eq_left ⟨p,k,t⟩
    omega
  omega

theorem wide {L : List (Box d)} (h : Double L) {e : Colors d} {b : Box d} {y : Bits d}
    (m : b∈L) (p : base e y b=1) (w : Wide (mask e b)) :
    area (fun z => base e z b)≤2+invoice L e b := by
  have u := Marshjay.mono _ _ (vertex h m w)
  rw [Marshjay.add] at u
  exact Nat.le_trans u (Nat.add_le_add (cap h p) (Nat.le_refl _))

end Ternary.MaskFree
