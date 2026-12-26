import Ternary.OwletUnits

/-! Exactly the unbridged ordinary occurrences and the leaves can contribute. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem low_mask (e : bid r m a = 1) : a.2 = false := by
  cases p : a.2
  · rfl
  rw [bid,price,p,ite_eq_left rfl] at e
  omega

theorem bridge_pick (v : bid r m a = 2) (p : a.2 = false) :
    ∃ i, Bridge r a i := by
  have t : raw r a.1 m = 2 := by simpa only [bid,price,p,Bool.false_eq_true,
    ite_false,Int.one_mul] using v
  obtain ⟨i,_,e⟩ := bridge_axis _ (.inl t)
  exact ⟨i,e⟩

theorem leaf_ord (e : Leaf L r m i) (k : 2 ≤ d) (h : Punctured L r) :
    ordinaryAt L r m = headways L r m := by
  apply eq_total
  intro a z
  by_cases v : 0 < bid r m a
  · have p : a.2 = false := by
      have := at_most_two k h m z
      by_cases w : bid r m a = 1
      · exact low_mask w
      exact (bridge_left k h z (e.blocks z (by omega) k h) v).2
    rw [p,ite_eq_right (by decide : false ≠ true)]
  simp [pos,v]

theorem not_leaf_ord (e : ∀ i, ¬Leaf L r m i) (k : 2 ≤ d) (h : Punctured L r) :
    ordinaryAt L r m = smallAt L r m := by
  apply eq_total
  intro a z
  by_cases w : bid r m a = 1
  · rw [low_mask w,penny,pos,w];decide
  have := at_most_two k h m z
  rw [penny,ite_eq_right w]
  by_cases p : a.2 = false
  · rw [p,ite_eq_right (by decide : false ≠ true)]
    by_cases v : 0 < bid r m a
    · have t : bid r m a = 2 := by omega
      obtain ⟨i,u⟩ := bridge_pick t p
      exact False.elim (e i ⟨a,z,by omega,u⟩)
    exact ite_eq_right v
  cases b : a.2 <;> first | rfl | contradiction

theorem bill_at (k : 2 ≤ d) (h : Punctured L r) (m : Word Bool d) :
    2 * spokes L r m ≤ ordinaryAt L r m ∧
    ordinaryAt L r m ≤ 2 * spokes L r m + smallAt L r m := by
  by_cases t : ∃ i, Leaf L r m i
  · obtain ⟨i,t⟩ := t
    have y := small_price k h m
    rw [rev_at h,t.odd h,ite_eq_right (by decide : (1:Nat) ≠ 0)] at y
    rw [spoke_yes t k h,leaf_ord t k h]
    omega
  have e : ∀ i, ¬ Leaf L r m i := fun i e => t ⟨i,e⟩
  rw [not_leaf_ord e k h,spoke_no e]
  omega

theorem ordinary_total (g : Bare L r) : maskSum d (ordinaryAt L r) = ord L := by
  change maskSum d (fun m => ordinaryAt L r m) = _
  induction L with
  | nil => simp [ordinaryAt,ord]
  | cons a L ih =>
    have p := g a List.mem_cons_self
    have t := ih (fun b z => g b (List.mem_cons_of_mem a z))
    simp only [ordinaryAt,ord,total_cons,mask_add] at t ⊢
    rw [t]
    cases e : a.2
    · simp only [Bool.false_eq_true,ite_false,incidence,copies,p]
    simp

theorem bill (k : 2 ≤ d) (h : Punctured L r) :
    2 * leaves L r ≤ ord L ∧ ord L ≤ 2 * leaves L r + thin L r ∧
    4 * size (Paid L r) ≤ thin L r := by
  have a := mask_mono (fun m => (bill_at k h m).1)
  have b := mask_mono (fun m => (bill_at k h m).2)
  have c := mask_mono (paid_small h)
  rw [grow,recount,ordinary_total h.clean] at a
  rw [ordinary_total h.clean,mask_add,grow,recount] at b
  rw [grow] at c
  exact ⟨a,b,c⟩

end Ternary.Owlet
