import Ternary.TropicbirdStrict

/-! Numbering and selecting bridge directions. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Positions are numbered from zero at the tail of the word. -/
def axes : {d : Nat} → Point d → Box d → List Nat
  | 0,_,_ => []
  | n+1,r,b => if b.1 = .omitOne r.1 then n :: axes r.2 b.2 else axes r.2 b.2

/-- Only used at matchesAt = 1, where there is exactly one choice. -/
def slot : {d : Nat} → Point d → Box d → Nat
  | 0,_,_ => 0
  | n+1,r,b => if b.1 = .one r.1 then n else slot r.2 b.2

theorem axes_lt {i : Nat} (hi : i ∈ axes r b) : i < d := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rw [axes] at hi
    split at hi
    · rcases List.mem_cons.mp hi with e|e
      · omega
      · exact Nat.lt_succ_of_lt (ih e)
    · exact Nat.lt_succ_of_lt (ih hi)

theorem axes_len (r : Point d) (b : Box d) :
    (axes r b).length = bridges r b := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [axes,bridges]; split <;> simp [ih]

theorem axes_once (r : Point d) (b : Box d) : (axes r b).Nodup := by
  induction d with
  | zero => exact List.nodup_nil
  | succ d ih =>
    rw [axes]
    split
    · exact List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl _ (axes_lt e),ih _ _⟩
    · exact ih _ _

abbrev Pick := Nat → Bool

def number (A : List Nat) (u : Pick) : Nat := total A (fun i => if u i then 1 else 0)

theorem isolate {A : List Nat} (h : A.Nodup) (i m : Nat) :
    total A (fun j => if j = i then m else 0) = if i ∈ A then m else 0 := by
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨e,n⟩ := List.nodup_cons.mp h
    rw [total_cons,ih n]
    by_cases f : a = i
    · subst a; simp [e]
    · simp [f,Ne.symm f]

def single (i : Nat) : Pick := fun j => decide (j = i)
def two (i j : Nat) : Pick := fun k => decide (k = i ∨ k = j)

theorem one_count {i : Nat} (hi : i ∈ axes r b) :
    number (axes r b) (single i) = 1 := by
  simp only [number,single,decide_eq_true_eq,isolate (axes_once r b),ite_eq_left hi]

theorem two_count {i j : Nat} (hi : i ∈ axes r b) (hj : j ∈ axes r b) (ne : i ≠ j) :
    number (axes r b) (two i j) = 2 := by
  have z (x : Nat) : (if two i j x then 1 else 0) =
      (if single i x then 1 else 0) + (if single j x then 1 else 0) := by
    simp only [single,two,decide_eq_true_eq]
    split <;> split <;> split <;> omega
  unfold number
  simp only [z,total_plus]
  change number (axes r b) (single i) + number (axes r b) (single j) = 2
  rw [one_count hi,one_count hj]

end Ternary.Veery
