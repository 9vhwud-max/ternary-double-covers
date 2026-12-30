import Ternary.BlacktopPointed

/-! Counting all singleton sides of a four-axis list. -/
namespace Ternary.Antvireo
open Lower Chart
set_option maxHeartbeats 5630000
set_option maxRecDepth 5636

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch
open Blacktop

theorem rank_four (L : List (Box 4)) (g : Nat → Nat) :
    total L (fun x => g (pairs x))=
      g 0*C L 0+g 1*C L 1+g 2*C L 2+g 3*C L 3+g 4*C L 4 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total L)
  funext x
  have h := pairs_le x
  rcases (show pairs x=0 ∨ pairs x=1 ∨ pairs x=2 ∨ pairs x=3 ∨ pairs x=4
      from by omega) with e|e|e|e|e <;> simp [e]

theorem count_four (L : List (Box 4)) :
    C L 0+C L 1+C L 2+C L 3+C L 4=L.length := by
  have h := rank_four L (fun _ => 1)
  rw [total_const] at h
  omega

theorem widths_four (L : List (Box 4)) :
    sumI (width L)=4*C L 0+5*C L 1+6*C L 2+7*C L 3+8*C L 4 := by
  rw [widths]
  exact rank_four L (fun n => 4+n)

end Ternary.Antvireo
