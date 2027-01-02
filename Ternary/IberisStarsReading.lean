import Ternary.IberisGuardTogether

/-! Read the first ordered endpoint count from the window alone. -/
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
def stars : {n : Nat} → Window n → Nat
  | 0,_ => 0
  | _+1,x => (if x.1=none then 1 else 0)+stars x.2

theorem side (s : Side) (y : Cut) (p : overlap y s=1) :
    sid true s y=(if y=none then 1 else 0) ∧
    sid true s y+sid false s y=1-isPair s := by
  cases y with
  | none => cases s <;> decide +revert
  | some b =>
    cases s with
    | one a => revert p; revert a b; decide
    | omitOne a => revert p; revert a b; decide

end Ternary.IberisStars
