import Ternary.GannetCap

/-! A unique contributing occurrence. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def nick (x : Nat) : Nat := if 0<x then 1 else 0

variable {α : Type} {B : List α} {f : α → Nat}

theorem nick_zero (h : total B (fun a => nick (f a)) = 0) : total B f = 0 := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    rw [total_cons] at h ⊢
    have ht := ih (by omega)
    unfold nick at h; split at h <;> omega

theorem nick_pos (h : 2 * total B (fun a => nick (f a)) < total B f) :
    0 < total B (fun a => nick (f a)) := by
  by_cases he : total B (fun a => nick (f a))=0
  · have := nick_zero he
    omega
  omega

theorem nick_unit (h : total B (fun a => nick (f a)) = 1) :
    ∃ u ∈ B, f u = total B f := by
  induction B with
  | nil => simp at h
  | cons a B ih =>
    rw [total_cons] at h
    by_cases e : f a=0
    · rw [e,show nick 0=0 by decide,Nat.zero_add] at h
      obtain ⟨u,hu,he⟩ := ih h
      exact ⟨u,by simp [hu],by rw [total_cons,e,Nat.zero_add,he]⟩
    have he : nick (f a) = 1 := ite_eq_left (by omega)
    rw [he] at h
    have ht := nick_zero (show total B (fun x => nick (f x))=0 by omega)
    exact ⟨a,by simp,by rw [total_cons,ht,Nat.add_zero]⟩

theorem member_le {a : α} (ha : a∈B) (f : α → Nat) : f a ≤ total B f := by
  induction B with
  | nil => cases ha
  | cons b B ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with e|e
    · rw [e]; omega
    · have := ih e; omega

end Ternary.Gannet
