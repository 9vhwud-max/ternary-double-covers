import Ternary.QuetzalSharp

/-! Finite parity and product rules. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

/-- Parity of the list of displayed bits, with occurrences retained. -/
def parity : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: A, f => Bool.xor (f a) (parity A f)

def every : List α → (α → Bool) → Bool
  | [], _ => true
  | a :: A, f => f a && every A f

variable {A B : List α} {f g : α → Bool}

theorem parity_congr (A : List α) (h : ∀ a ∈ A, f a = g a) :
    parity A f = parity A g := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [parity,parity,h a (by simp),ih (fun i u => h i (List.mem_cons_of_mem _ u))]

theorem parity_off (A : List α) (h : ∀ a ∈ A, f a = false) : parity A f = false := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [parity,h a (by simp),ih (fun i u => h i (List.mem_cons_of_mem _ u))]
    rfl

theorem parity_xor (A : List α) (f g : α → Bool) :
    parity A (fun a => Bool.xor (f a) (g a)) = Bool.xor (parity A f) (parity A g) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have s (w x y z : Bool) :
        Bool.xor (Bool.xor w x) (Bool.xor y z) = Bool.xor (Bool.xor w y) (Bool.xor x z) := by
      revert w x y z; decide
    simp only [parity,ih,s (f a) (g a)]

theorem parity_and (A : List α) (b : Bool) (f : α → Bool) :
    parity A (fun a => b && f a) = (b && parity A f) := by
  cases b
  · exact parity_off _ (fun _ _ => rfl)
  · simp

theorem parity_map (A : List α) (f : α → β) (h : β → Bool) :
    parity (A.map f) h = parity A (fun a => h (f a)) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [parity,ih]

theorem parity_join (A B : List α) (f : α → Bool) :
    parity (A ++ B) f = Bool.xor (parity A f) (parity B f) := by
  induction A with
  | nil => simp [parity]
  | cons a A ih => simp [parity,ih]

theorem parity_flat (A : List α) (f : α → List β) (h : β → Bool) :
    parity (A.flatMap f) h = parity A (fun a => parity (f a) h) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [parity,parity_join,ih]

theorem parity_perm (h : A.Perm B) (f : α → Bool) : parity A f = parity B f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [parity,ih]
  | swap a b A =>
    simp only [parity]
    rw [← Bool.xor_assoc,Bool.xor_comm (f b) (f a),Bool.xor_assoc]
  | trans _ _ f g => exact f.trans g

theorem parity_filter (A : List α) (f g : α → Bool) :
    parity (A.filter f) g = parity A (fun a => f a && g a) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases h : f a <;> simp [parity,h,ih]

theorem parity_card (A : List α) (f : α → Bool) :
    (A.filter f).length % 2 = (parity A f).toNat := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [parity]
    cases h : f a <;> cases g : parity A f <;> simp [h,g] at ih ⊢ <;> omega

theorem every_iff (A : List α) (f : α → Bool) :
    every A f = true ↔ ∀ a ∈ A, f a = true := by
  induction A with
  | nil => simp [every]
  | cons a A ih => simp [every,ih]

end Ternary.Razorbill
