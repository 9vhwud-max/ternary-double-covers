import Ternary.CrimsonchatKeys

/-! Group the signed coefficients by their actual images. -/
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

theorem by_key (A : List α) (f : α → β) (w : α → Int) (g : β → Int) :
    zsum (keys f A) (fun y => netAt A f w y * g y) =
      zsum A (fun a => w a * g (f a)) := by
  have aux (y : β) : netAt A f w y * g y =
      zsum A (fun a => (if f a = y then w a else 0) * g y) := by
    unfold netAt
    induction A with
    | nil => simp [zsum]
    | cons a A ih => rw [zsum_cons,zsum_cons,Int.add_mul,ih]
  simp only [aux]
  rw [Blossomhead.exchange]
  have hv (a : α) (ha : a ∈ A) :
      zsum (keys f A) (fun y => (if f a = y then w a else 0) * g y) = w a * g (f a) := by
    rw [one_at _ _ (unique_keys f A),ite_eq_left (listed.mpr ⟨a,ha,rfl⟩)]
  apply Int.le_antisymm
  · exact zsum_le fun _ h => Int.le_of_eq (hv _ h)
  exact zsum_le fun _ h => Int.le_of_eq (hv _ h).symm

theorem positive_member (h : 0 < netAt A f w c) :
    ∃ a ∈ A, f a = c ∧ 0 < w a := by
  obtain ⟨a,ha,he⟩ := live (f:=fun a => if f a = c then w a else 0) h
  split at he
  · exact ⟨a,ha,by assumption,he⟩
  omega

end Ternary.Crimsonchat
