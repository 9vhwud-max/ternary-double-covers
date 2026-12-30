import Ternary.ShamaPrice

/-! Expanding an arbitrary eight-axis rank statistic. -/
namespace Ternary.Redcap
open Lower Chart
set_option maxHeartbeats 5690000
set_option maxRecDepth 5696

open Meadowlark Copperbird
open Joint hiding row
open Xenicus Sapayoa
variable {d : Nat} {B : List (Box (d+2))}
open Shama

theorem rank_eight (L : List (Box 8)) (g : Nat → Nat) :
    total L (fun x => g (pairs x))=
      g 0*C L 0+g 1*C L 1+g 2*C L 2+g 3*C L 3+g 4*C L 4+g 5*C L 5+g 6*C L 6+g 7*C L 7+g 8*C L 8 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total L)
  funext x
  have h := pairs_le x
  rcases (show pairs x=0 ∨ pairs x=1 ∨ pairs x=2 ∨ pairs x=3 ∨ pairs x=4 ∨ pairs x=5 ∨ pairs x=6 ∨ pairs x=7 ∨ pairs x=8
      from by omega) with e|e|e|e|e|e|e|e|e <;> simp [e]

theorem count_eight (L : List (Box 8)) :
    C L 0+C L 1+C L 2+C L 3+C L 4+C L 5+C L 6+C L 7+C L 8=L.length := by
  have h := rank_eight L (fun _ => 1)
  rw [total_const] at h
  omega

theorem widths_eight (L : List (Box 8)) :
    sumI (width L)=8*C L 0+9*C L 1+10*C L 2+11*C L 3+12*C L 4+13*C L 5+14*C L 6+15*C L 7+16*C L 8 := by
  rw [widths]
  exact rank_eight L (fun n => 8+n)

end Ternary.Redcap
