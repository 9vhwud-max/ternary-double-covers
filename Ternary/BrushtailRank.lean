import Ternary.SapayoaTop

/-! The four bins and the sum of widths on a cube. -/
namespace Ternary.Brushtail
open Lower Chart
set_option maxHeartbeats 5580000
set_option maxRecDepth 5586

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa

theorem rank_three (L : List (Box 3)) (g : Nat → Nat) :
    total L (fun x => g (pairs x))=
      g 0*C L 0+g 1*C L 1+g 2*C L 2+g 3*C L 3 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total L)
  funext x
  have h := pairs_le x
  rcases (show pairs x=0 ∨ pairs x=1 ∨ pairs x=2 ∨ pairs x=3
      from by omega) with e|e|e|e <;> simp [e]

theorem count_three (L : List (Box 3)) :
    C L 0+C L 1+C L 2+C L 3=L.length := by
  have h := rank_three L (fun _ => 1)
  rw [total_const] at h
  omega

theorem widths_three (L : List (Box 3)) :
    sumI (width L)=3*C L 0+4*C L 1+5*C L 2+6*C L 3 := by
  rw [widths]
  exact rank_three L (fun n => 3+n)

end Ternary.Brushtail
