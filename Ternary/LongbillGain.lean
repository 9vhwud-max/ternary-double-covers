import Ternary.LongbillPrivate

/-! A charged row pays the squares of all private neighbours of a given colour. -/
namespace Ternary.Longbill
open Lower Chart
set_option maxHeartbeats 3970000
set_option maxRecDepth 4096

open scoped Classical
open Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
noncomputable def gain (q : Window d) (G E : Window d → Prop) (t : Window d → α)
    (f : Window d → Int) (y z : Window d) : Int :=
  if Private q G E t y z then f y*f y else 0

theorem credit (h : Sparse f G) (n : run q f z=0) (a : α) (t : Window d → α) :
    value (grid d) (fun y => if t y=a then gain q G E t f y z else 0) ≤
      work q f (fun y => t y=a) z := by
  let R (y : Window d) := if t y=a then gain q G E t f y z else 0
  change value (grid d) R ≤ _
  by_cases w : ∃ y, t y=a ∧ Private q G E t y z
  · obtain ⟨y,l,u⟩ := w
    subst a
    have e (b) (_ : b∈grid d) (p : b≠y) : R b=0 := by
      by_cases k : t b=t y
      · have no : ¬Private q G E t b z := fun j => p (u.2.2 _ j.2.1 k)
        simp [R,gain,no]
      simp [R,k]
    rw [alone (grid_nodup d) (grid_mem y) e]
    unfold work
    simp only [n,Int.sub_zero]
    rw [show R y=f y*f y by simp [R,gain,u]]
    exact Int.le_of_eq (piece_sq (t:=t) h u.2.1 u.2.2).symm
  have e (b) (_ : b∈grid d) : R b=0 := by
    by_cases k : t b=a
    · have no : ¬ Private q G E t b z := fun j => w ⟨b,k,j⟩
      simp [R,gain,no]
    simp [R,k]
  rw [Crowtit.empty _ e]
  unfold work
  simp only [n,Int.sub_zero]
  exact square_nonneg _

end Ternary.Longbill
