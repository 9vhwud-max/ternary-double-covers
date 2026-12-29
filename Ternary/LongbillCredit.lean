import Ternary.LongbillGain

/-! Sum over the colours and cancel unambiguous rows. -/
namespace Ternary.Longbill
open Lower Chart
set_option maxHeartbeats 3970000
set_option maxRecDepth 4096

open scoped Classical
open Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
theorem credit_sum (h : Sparse f G) (r : ∀ y, G y → t y∈P)
    (p : P.Nodup) (n : run q f z=0) (E : Window d → Prop) :
    value (grid d) (fun y => gain q G E t f y z)≤bill q P t f z := by
  let F (a : α) (y : Window d) := if t y=a then gain q G E t f y z else 0
  have split (y : Window d) : value P (fun a => F a y)=gain q G E t f y z := by
    by_cases m : G y
    · rw [alone p (r y m) (fun a _ v => by simp [F,Ne.symm v])]
      simp [F]
    have v : ¬ Private q G E t y z := fun g => m g.2.1.2
    rw [Crowtit.empty P (fun _ _ => by simp [F,gain,v])]
    simp [gain,v]
  have e := exchange P (grid d) F
  simp only [split] at e
  rw [← e]
  exact Crowtit.mono P (fun a _ => credit (E:=E) h n a t)

theorem one_label (h : Sparse f G) (m : ∀ u v, Notice G q z u → Notice G q z v →
    t u=t v) (P : List α) : bill q P t f z=0 := by
  apply Crowtit.empty
  intro a _
  by_cases j : ∃ y, Notice G q z y ∧ t y=a
  · obtain ⟨y,k,r⟩ := j
    have e : run q (piece t a f) z=run q f z := by
      apply depends
      intro u p
      by_cases v : G u
      · exact piece_eq ((m u y ⟨p,v⟩ k).trans r)
      simp [piece,mask,h _ v]
    unfold piece at e
    simp [work,e]
  have e := piece_zero h (q:=q) (z:=z) (t:=t) (a:=a) (fun y l v => j ⟨y,l,v⟩)
  unfold piece at e
  simp [work,e]

end Ternary.Longbill
