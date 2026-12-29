import Ternary.CrowtitTwice

/-! Singleton neighbours inside a colour class have an exact signed square. -/
namespace Ternary.Longbill
open Lower Chart
set_option maxHeartbeats 3970000
set_option maxRecDepth 4096

open scoped Classical
open Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
def Notice (G : Window d → Prop) (q z y : Window d) : Prop :=
  Step q z y ∧ G y

def Private (q : Window d) (G E : Window d → Prop) (t : Window d → α)
    (y z : Window d) : Prop :=
  E z ∧ Notice G q z y ∧ ∀ u, Notice G q z u → t u=t y → u=y

noncomputable def piece (t : Window d → α) (a : α) (f : Window d → Int) :=
  mask (fun y => t y=a) f

noncomputable def bill (q : Window d) (P : List α) (t : Window d → α)
    (f : Window d → Int) (z : Window d) :=
  value P (fun a => work q f (fun y => t y=a) z)

theorem no_bill (q : Window d) (P : List α) (t : Window d → α)
    (f : Window d → Int) : value (grid d) (bill q P t f)=0 := by
  have h := exchange P (grid d) (fun a => work q f (fun y => t y=a))
  unfold bill
  rw [← h]
  exact (Crowtit.empty P (f:=fun a => value (grid d) (work q f (fun y => t y=a)))
    (fun _ _ => cancellation ..))

theorem piece_eq (m : t y=a) : piece t a f y=f y := by simp [piece,mask,m]

theorem piece_zero (h : Sparse f G) (r : ∀ y, Notice G q z y → t y≠a) :
    run q (piece t a f) z=0 := by
  apply absent
  intro y u
  by_cases e : G y
  · simp [piece,mask,r y ⟨u,e⟩]
  simp [piece,mask,h _ e]

theorem piece_sq (h : Sparse f G) (m : Notice G q z y)
    (u : ∀ v, Notice G q z v → t v=t y → v=y) :
    run q (piece t (t y) f) z*run q (piece t (t y) f) z=f y*f y := by
  rw [Crowtit.single _ m.1,piece_eq rfl]
  intro v e l
  by_cases j : G v
  · have w : t v≠t y := fun b => l (u v ⟨e,j⟩ b)
    simp [piece,mask,w]
  simp [piece,mask,h _ j]

end Ternary.Longbill
