import Ternary.MixedFiberProfile

/-! Sizes and occupied sizes of the labelled blocks of the mixed example.
The counts here do not assume that a block is connected. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode

def pocket (v : Cut) (x : Window 5) : Bool :=
  axis x 1 == some 2 && axis x 4 == v

def mainPart (x : Window 5) : Bool :=
  !(pocket (some 2) x || pocket none x)

set_option maxHeartbeats 1500000 in
theorem pocketTwo :
    census 1 1 (mask (fun x => U x && pocket (some 2) x)) = 42 ∧
    census 1 1 (mask (fun x => P x && pocket (some 2) x)) = 24 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem pocketStar :
    census 1 1 (mask (fun x => U x && pocket none x)) = 42 ∧
    census 1 1 (mask (fun x => P x && pocket none x)) = 24 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem mainCounts :
    census 1 1 (mask (fun x => U x && mainPart x)) = 408 ∧
    census 1 1 (mask (fun x => P x && mainPart x)) = 192 := by
  constructor <;> decide +kernel

theorem partMass (f : Window 5 → Bool) :
    subtotal (mask (fun x => U x && f x)) (count B) =
      2 * census 1 1 (mask (fun x => P x && f x)) := by
  rw [subtotal,count_eq,←census_mul]
  apply congrArg (census 1 1)
  funext x
  have h := Nat.le_trans (nesting x).1 (nesting x).2
  unfold fast mask at *
  cases hp : P x <;> cases hu : U x <;> cases hf : f x <;> simp [hp,hu,hf] at *

theorem mainDeficit :
    census 1 1 (mask (fun x => U x && mainPart x)) =
      subtotal (mask (fun x => U x && mainPart x)) (count B) + 24 := by
  rw [mainCounts.1,partMass,mainCounts.2]

end Ternary.Active.Refine.Foot.Mixed
