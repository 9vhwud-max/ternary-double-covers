import Ternary.LongbillCredit

/-! Two neighbours split the signed image into two single contributions. -/
namespace Ternary.Fantailshrike
open Lower Chart
set_option maxHeartbeats 3980000
set_option maxRecDepth 4096

open scoped Classical
open Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
def Two (G : Window d → Prop) (q z : Window d) : Prop :=
  ∀ y u, Notice G q z y → Notice G q z u → y≠u →
    ∀ v, Notice G q z v → v=y ∨ v=u

noncomputable def debt (q : Window d) (G B : Window d → Prop) (f : Window d → Int)
    (y z : Window d) : Int :=
  if B z ∧ Notice G q z y then f y*f y else 0

theorem parallel (h : Sparse f G) {u : Window d} (n : Two G q z)
    (i : Notice G q z y) (j : Notice G q z u) (e : t y≠t u) :
    (run q (piece t (t y) f) z)*(run q (piece t (t y) f) z)=f y*f y ∧
    run q (piece t (t y) f) z+run q (piece t (t u) f) z=run q f z := by
  have v : y≠u := fun q => e (congrArg t q)
  refine ⟨piece_sq h i ?_,?_⟩
  · intro l m w
    exact (n _ _ i j v _ m).resolve_right (fun k => e (w.symm.trans (congrArg t k)))
  have a := linear_run q 1 1 (piece t (t y) f) (piece t (t u) f) z
  simp only [Int.one_mul] at a
  rw [←a]
  apply depends
  intro l m
  by_cases k : G l
  · rcases n _ _ i j v _ ⟨m,k⟩ with rfl|rfl <;> simp [piece,mask,e,Ne.symm e]
  simp [piece,mask,h _ k]

end Ternary.Fantailshrike
