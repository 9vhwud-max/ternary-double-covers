import Ternary.FantailshrikeSquare

/-! Balance paid, discounted and unambiguous rows. -/
namespace Ternary.Fantailshrike
open Lower Chart
set_option maxHeartbeats 3980000
set_option maxRecDepth 4096

open scoped Classical
open Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
def Clear (G : Window d → Prop) (q : Window d) (t : Window d → α) (z : Window d) :=
  ∀ y u, Notice G q z y → Notice G q z u → t y=t u

theorem in_debt (h : Sparse f G) (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    (n : Two G q z) (m : B z) :
    0≤bill q P t f z+value (grid d) (fun y => debt q G B f y z) := by
  by_cases e : ∃ y u, Notice G q z y ∧ Notice G q z u ∧ t y≠t u
  · obtain ⟨y,u,i,j,k⟩ := e
    exact bad_pair h r p n m i j k
  have w : Clear G q t z := fun y u i j =>
    Classical.byContradiction fun k => e ⟨y,u,i,j,k⟩
  rw [one_label h w P,Int.zero_add]
  apply Crowtit.order
  intro y _
  unfold debt
  split
  · exact square_nonneg _
  exact Int.le_refl _

theorem row (h : Sparse f G) (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    (n : ∀ z, B z → Two G q z)
    (z0 : ∀ z, E z → run q f z=0)
    (w : ∀ z, ¬E z → ¬B z → Clear G q t z) (z : Window d) :
    value (grid d) (fun y => gain q G E t f y z) ≤
      bill q P t f z+value (grid d) (fun y => debt q G B f y z) := by
  by_cases e : E z
  · have l : 0≤value (grid d) (fun y => debt q G B f y z) := by
      apply Crowtit.order
      intro y _
      unfold debt
      split
      · exact square_nonneg _
      exact Int.le_refl _
    have := credit_sum h r p (z0 z e) E
    omega
  rw [Crowtit.empty (grid d) (f:=fun y => gain q G E t f y z) (fun _ _ =>
    by simp [gain,Private,e])]
  by_cases k : B z
  · exact in_debt h r p (n z k) k
  rw [one_label h (w z e k) P,Crowtit.empty (grid d)
      (f:=fun y => debt q G B f y z) (fun _ _ => by simp [debt,k])]
  exact Int.le_refl _

end Ternary.Fantailshrike
