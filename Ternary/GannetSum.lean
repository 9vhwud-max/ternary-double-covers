import Ternary.GannetLarge

/-! List sums and the two alternative letters. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


variable {α : Type}

theorem zsum_le {f g : α → Int} {B : List α}
    (h : ∀ a ∈ B, f a ≤ g a) : zsum B f ≤ zsum B g := by
  induction B with
  | nil => exact Int.le_refl _
  | cons a B ih =>
    rw [zsum_cons,zsum_cons]
    exact Int.add_le_add (h a (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem zsum_plus (B : List α) (f g : α → Int) :
    zsum B (fun a => f a + g a) = zsum B f + zsum B g := by
  induction B with
  | nil => rfl
  | cons a B ih => simp only [zsum_cons,ih]; omega

theorem zsum_cast (B : List α) (f : α → Nat) :
    zsum B (fun a => (f a : Int)) = (total B f : Int) := by
  induction B with
  | nil => rfl
  | cons a B ih => rw [zsum_cons,total_cons,ih,Int.natCast_add]

theorem zsum_nonneg {f : α → Int} {B : List α}
    (h : ∀ a ∈ B, 0 ≤ f a) : 0 ≤ zsum B f := by
  induction B with
  | nil => exact Int.le_refl _
  | cons a B ih =>
    rw [zsum_cons]
    exact Int.add_nonneg (h a (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem zsum_member {f : α → Int} {B : List α} {a : α}
    (h : ∀ u ∈ B, 0 ≤ f u) (ha : a∈B) : f a ≤ zsum B f := by
  induction B with
  | nil => cases ha
  | cons b B ih =>
    have ht : ∀ u ∈ B, 0 ≤ f u := fun u hu => h u (by simp [hu])
    have hb := h b (by simp)
    rw [zsum_cons]
    rcases List.mem_cons.mp ha with e|e
    · subst b; have := zsum_nonneg ht; omega
    · have := ih ht e; omega

theorem alt (x : Fin 3) : ∃ p q : Fin 3, p≠x ∧ q≠x ∧ p≠q := by
  revert x; decide

theorem cheap (x : Fin 3) (s : Side) (t : Bool) (p q : Fin 3)
    (hp : p≠x) (hq : q≠x) (hpq : p≠q) (hne : s ≠ .one x) :
    cell x s t ≤ (s.hit p : Int) + s.hit q := by
  cases s <;> rename_i y <;> revert y x t p q <;> decide

theorem other_hit (x : Fin 3) (s : Side) (h : s ≠ .one x) :
    ∃ p : Fin 3, p≠x ∧ s.hit p=1 := by
  cases s <;> rename_i y <;> revert y x <;> decide

end Ternary.Gannet
