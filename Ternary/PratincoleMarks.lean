import Ternary.PratincolePrice

/-! A whole mark rectangle consumes at most one unit. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem price_marks (M : List (Box j)) :
    bill (j:=j) (fun w => total M (mark w)≠0) ≤ M.length := by
  induction j with
  | zero =>
    cases M with
    | nil => simp [bill]
    | cons b L => rw [bill,List.length_cons];split <;> omega
  | succ j ih =>
    apply down
    simp only [mark_crop]
    exact Nat.le_trans (four_mono (fun u => ih (crop u M))) (Nat.le_of_eq (crop_len _))

theorem single_mark (b : Box j) : bill (j:=j) (fun w => mark w b=1)≤1 := by
  apply Nat.le_trans _ (price_marks [b])
  apply restrict
  intro w h; simp [h]

theorem rank_one {Z : Region j} (b : Box j) (h : ∀ w, Z w → mark w b=1) :
    bill Z≤1 := Nat.le_trans (restrict h) (single_mark b)

end Ternary.Pratincole
