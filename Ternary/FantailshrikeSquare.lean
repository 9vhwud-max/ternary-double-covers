import Ternary.FantailshrikePair

/-! The loss on a two-neighbour row is at most the sum of the two squares. -/
namespace Ternary.Fantailshrike
open Lower Chart
set_option maxHeartbeats 3980000
set_option maxRecDepth 4096

open scoped Classical
open Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
theorem nonlinear (u v w : Int) (e : u+v=w) :
    0≤u*(u-w)+v*(v-w)+(u*u+v*v) := by
  subst w
  have t : u*(u-(u+v))+v*(v-(u+v))+(u*u+v*v)=(u-v)*(u-v) := by grind
  rw [t]
  exact square_nonneg _

theorem bad_pair (h : Sparse f G) (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    {u : Window d} (n : Two G q z) (m : B z)
    (i : Notice G q z y) (j : Notice G q z u) (e : t y≠t u) :
    0≤bill q P t f z+value (grid d) (fun y => debt q G B f y z) := by
  have v : y≠u := fun q => e (congrArg t q)
  have f1 (a : α) (_ : a∈P) (w : a≠t y) (g : a≠t u) :
      work q f (fun y => t y=a) z=0 := by
    have d := piece_zero h (q:=q) (z:=z) (t:=t) (a:=a) (by
      intro b l
      rcases n _ _ i j v _ l with rfl|rfl
      · exact Ne.symm w
      exact Ne.symm g)
    unfold piece at d
    simp [work,d]
  have f2 (x) (_ : x∈grid d) (w : x≠y) (g : x≠u) : debt q G B f x z=0 := by
    have d : ¬ Notice G q z x := fun a => (n _ _ i j v _ a).elim w g
    simp [debt,d]
  unfold Longbill.bill
  rw [exactly_two p (r y i.2) (r u j.2) e f1,
      exactly_two (grid_nodup d) (grid_mem y) (grid_mem u) v f2]
  obtain ⟨a,b⟩ := parallel h n i j e
  have c := (parallel h n j i (Ne.symm e)).1
  rw [show debt q G B f y z=f y*f y by simp [debt,m,i],
      show debt q G B f u z=f u*f u by simp [debt,m,j],←a,←c]
  exact nonlinear _ _ _ b

end Ternary.Fantailshrike
