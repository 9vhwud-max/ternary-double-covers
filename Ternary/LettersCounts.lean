import Ternary.LabelDefs
import Ternary.Lower

/-! Elementary occurrence counts for recovering the labels of an optimal
cover. The order of occurrences is immaterial; no set conversion is used. -/
namespace Ternary.Label.Recovery
open Lower

abbrev F := Fin 3
abbrev P := Point 3
abbrev R := F × P

open scoped Classical

variable {α β : Type}

noncomputable def n (L : List α) (p : α → Prop) :=
  total L (fun x => if p x then 1 else 0)

@[simp] theorem nnil (p : α → Prop) : n [] p = 0 := rfl

@[simp] theorem ncons (x : α) (L : List α) (p : α → Prop) :
    n (x::L) p = (if p x then 1 else 0) + n L p := total_cons _ _ _

@[simp] theorem nappend (L M : List α) (p : α → Prop) :
    n (L ++ M) p = n L p + n M p := by
  induction L <;> simp_all [Nat.add_assoc]

theorem nmap (L : List α) (f : α → β) (p : β → Prop) :
    n (L.map f) p = n L (fun x => p (f x)) := by
  induction L <;> simp_all

theorem ncongr {L : List α} {p q : α → Prop}
    (h : ∀ x ∈ L, p x ↔ q x) : n L p = n L q := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [ncons, ncons, ih (fun y hy => h y (by simp [hy]))]
    simp [h x (by simp)]

theorem npos {L : List α} {p : α → Prop} :
    0 < n L p ↔ ∃ x ∈ L, p x := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [ncons, Nat.add_pos_iff_pos_or_pos, ih]
    by_cases h : p x <;> simp [h]

theorem nsplit (L : List α) (p q : α → Prop) :
    n L (fun x => p x ∧ q x) + n L (fun x => p x ∧ ¬ q x) = n L p := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [ncons]
    grind

theorem nboth {L : List α} {p q t : α → Prop}
    (d : ∀ x, p x → q x → False)
    (h : ∀ x, p x → t x) (k : ∀ x, q x → t x) :
    n L p + n L q ≤ n L t := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x L ih =>
    simp only [ncons]
    grind

theorem ntri (L : List α) (p : α → Prop) (f : α → F) :
    n L (fun x => p x ∧ f x ≠ 0) + n L (fun x => p x ∧ f x ≠ 1) +
    n L (fun x => p x ∧ f x ≠ 2) = 2 * n L p := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [ncons]
    have := (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) (f x)
    rcases this with e|e|e <;> by_cases hp : p x <;> simp [hp,e] at ih ⊢ <;> omega

theorem nall (L : List α) (f : α → F) :
    n L (fun x => f x = 0) + n L (fun x => f x = 1) +
    n L (fun x => f x = 2) = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have := (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) (f x)
    rcases this with e|e|e <;> simp [e] <;> omega

theorem nperm {L M : List α} (h : L.Perm M) (p : α → Prop) :
    n L p = n M p := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [ncons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem perm_of_nle {L M : List α} (e : L.length = M.length)
    (h : ∀ a, n L (fun x => x = a) ≤ n M (fun x => x = a)) : L.Perm M := by
  induction L generalizing M with
  | nil => cases M <;> simp_all
  | cons a L ih =>
    have ha : 0 < n M (fun x => x = a) := Nat.lt_of_lt_of_le (by simp; omega) (h a)
    have ha' : a ∈ M := by simpa using (npos.mp ha : ∃ x ∈ M, x=a)
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha'
    have aux : L.Perm (s ++ t) := by
      apply ih (by simp at e ⊢; omega)
      intro b
      have := h b
      simp only [ncons, nappend] at this ⊢
      omega
    exact (List.Perm.cons a aux).trans List.perm_middle.symm

end Ternary.Label.Recovery
