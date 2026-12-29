import Ternary.SkylarkfinchImage

/-! Collect distinct values of an arbitrary function. -/
namespace Ternary.Crimsonchat
open Lower Chart
set_option maxHeartbeats 5080000
set_option maxRecDepth 5086

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

variable {β : Type} {f : α → β} {w : α → Int} {A : List α} {c : β}

/-- A list with one representative value, not one entry, per fibre. -/
noncomputable def keys (f : α → β) : List α → List β
  | [] => []
  | a::A => if f a ∈ keys f A then keys f A else f a :: keys f A

theorem listed : c ∈ keys f A ↔ ∃ a ∈ A, f a = c := by
  induction A with
  | nil => simp [keys]
  | cons a A ih =>
    rw [keys]
    constructor
    · intro hc
      by_cases e : c = f a
      · exact ⟨a,List.mem_cons_self,e.symm⟩
      have hu : c ∈ keys f A := by
        split at hc
        · exact hc
        exact (List.mem_cons.mp hc).resolve_left e
      obtain ⟨u,hu,he⟩ := ih.mp hu
      exact ⟨u,List.mem_cons_of_mem a hu,he⟩
    rintro ⟨u,hu,he⟩
    rcases List.mem_cons.mp hu with e|e
    · subst u
      subst c
      split
      · assumption
      exact List.mem_cons_self
    have hx := ih.mpr ⟨u,e,he⟩
    split
    · exact hx
    exact List.mem_cons_of_mem _ hx

theorem unique_keys (f : α → β) (A : List α) : (keys f A).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a A ih =>
    rw [keys]
    split
    · exact ih
    · next he => exact List.nodup_cons.mpr ⟨he,ih⟩

noncomputable def netAt (A : List α) (f : α → β) (w : α → Int) (c : β) :=
  zsum A (fun a => if f a = c then w a else 0)

theorem one_at (B : List β) (g : β → Int) (hB : B.Nodup) (u : Int) :
    zsum B (fun y => (if c = y then u else 0) * g y) =
      if c ∈ B then u * g c else 0 := by
  induction B with
  | nil => simp [zsum]
  | cons y B ih =>
    rw [List.nodup_cons] at hB
    rw [zsum_cons,ih hB.2]
    by_cases e : c = y
    · subst y; simp [hB.1]
    simp [e]

end Ternary.Crimsonchat
