import Ternary.VioletBudget

/-! A concentrated rank-one column at cost at most twenty-two. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Support

private def settled (a : P4) := decide (c41 a=9 →
  (6 ≤ a.1.1.1.2 → a.1.1.1.2=9) ∧ (6 ≤ a.1.1.2.1 → a.1.1.2.1=9) ∧
  (6 ≤ a.1.2.1.1 → a.1.2.1.1=9) ∧ (6 ≤ a.2.1.1.1 → a.2.1.1.1=9))

private theorem sweep : Aster.tables.all settled = true := by decide +kernel

theorem small_four {A : List (Box 4)} (h : Double A) (i : Fin 4)
    (sz : A.length ≤ 22) (b : C A 1 = 9) (u : 6 ≤ Xi A i) :
    Xi A i = 9 ∧ (A.length=21 → C A 2=0) := by
  have w : settled (table A)=true ∧ (A.length=21 → c42 (table A)=0) := by
    have := four_exact.2 _ h
    rcases (show A.length=21 ∨ A.length=22 by omega) with e|e
    · have r := optimal_four_support h e
      rw [← table_prof] at r
      rcases r with r|r|r|r <;> rw [r] <;> exact ⟨by decide +kernel,fun _ => rfl⟩
    · exact ⟨List.all_eq_true.mp sweep _ (Aster.upper h e),fun z => False.elim (by omega)⟩
  have e1 : C A 1 = c41 (table A) := by
    unfold C; rw [rank_table A (fun k => if k=1 then 1 else 0)]; simp
  have e2 : C A 2 = c42 (table A) := by
    unfold C; rw [rank_table A (fun k => if k=2 then 1 else 0)]; simp
  rw [e1] at b; rw [e2]
  refine ⟨?_,w.2⟩
  have y := of_decide_eq_true w.1 b
  have a0 : Xi A 0 = (table A).1.1.1.2 := (Joint.freq_one A 0).symm
  have a1 : Xi A 1 = (table A).1.1.2.1 := (Joint.freq_one A 1).symm
  have a2 : Xi A 2 = (table A).1.2.1.1 := (Joint.freq_one A 2).symm
  have a3 : Xi A 3 = (table A).2.1.1.1 := (Joint.freq_one A 3).symm
  have z : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  rcases z i with rfl|rfl|rfl|rfl
  · rw [a0] at u ⊢; exact y.1 u
  · rw [a1] at u ⊢; exact y.2.1 u
  · rw [a2] at u ⊢; exact y.2.2.1 u
  · rw [a3] at u ⊢; exact y.2.2.2 u

def wt2 : Probe := fun _ k => if k=2 then 1 else 0

variable {L : List (Box 6)} {s t j : I} {u v : Letter}

theorem inside_four (h : Double L) (hn : s ≠ t) (hs : s ≠ j) (ht : t ≠ j)
    (sz : inspect L s u t v wtSize ≤ 22)
    (b : inspect L s u t v wt1 = 9) (a : 6 ≤ inspect L s u t v (col j)) :
    inspect L s u t v (col j) = 9 ∧
      (inspect L s u t v wtSize=21 → inspect L s u t v wt2=0) := by
  obtain ⟨g,e⟩ := keep s t hn
  obtain ⟨k,hk⟩ := retained hn hs ht g e
  have w := view_at L s u t v g e wtSize (fun _ => 1) (fun _ => rfl)
  rw [total_const,Nat.one_mul] at w
  have q := view_at L s u t v g e (col j)
    (fun x => if pairs x=1 then isPair (axis x k) else 0)
    (fun x => by unfold col; rw [hk,rest x s t g e]; rfl)
  rw [w] at sz
  rw [q] at a
  rw [view_at L s u t v g e wt1 (fun x => if pairs x=1 then 1 else 0)
        (fun x => by unfold wt1; rw [rest x s t g e])] at b
  rw [w,q,view_at L s u t v g e wt2 (fun x => if pairs x=2 then 1 else 0)
        (fun x => by unfold wt2; rw [rest x s t g e])]
  exact small_four (restrict_double (restrict_double h s u) g v) k sz b a

end Ternary.Willow
