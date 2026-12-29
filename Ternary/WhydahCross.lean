import Ternary.GraywingBooks

/-! The two smallest possible counts of matching fixed singleton switches. -/
namespace Ternary.Whydah
open Lower Chart
set_option maxHeartbeats 5120000
set_option maxRecDepth 5126

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird
open Graywing

/-- Number of matching singletons tested away from the base bit. -/
def jumps : {d : Nat} → Panel d → Point d → Box d → Nat
  | _, .endp, _, _ => 0
  | _, .keep q, r, b => jumps q r.2 b.2
  | _, .fix t q, r, b =>
      if t = true ∧ b.1 = .one r.1 then jumps q r.2 b.2 + 1 else jumps q r.2 b.2

def ones : {d : Nat} → Panel d → Nat
  | _, .endp => 0
  | _, .keep q => ones q
  | _, .fix t q => if t then ones q + 1 else ones q

theorem jumps_bound (q : Panel d) (r : Point d) (b : Box d) :
    jumps q r b ≤ ones q := by
  induction q with
  | endp => exact Nat.le_refl _
  | keep q ih => exact ih _ _
  | fix t q ih =>
    have := ih r.2 b.2
    cases t
    · simpa only [jumps,ones,Bool.false_eq_true,false_and,ite_false] using this
    · change (if true = true ∧ b.1 = .one r.1 then jumps q r.2 b.2 + 1 else jumps q r.2 b.2)
        ≤ ones q + 1
      split <;> omega

theorem entry (v : Fin 3) (s : Side) (t : Bool) (h : cell v s t ≠ 0) :
    (t = true ∧ s = .one v ∧ cell v s t < 0) ∨
    (decide (s.hit v = 0) = t ∧ 0 < cell v s t ∧ ¬(t = true ∧ s = .one v)) := by
  cases s <;> rename_i w <;> revert v w t <;> decide

theorem start (q : Panel d) (r : Point d) (b : Box d) (h : scalar q r b ≠ 0) :
    (jumps q r b = 0 → inside q (base r b) = 1 ∧ 0 < scalar q r b) ∧
    (jumps q r b = 1 → scalar q r b < 0) := by
  induction q with
  | endp => exact ⟨fun _ => ⟨rfl,Int.zero_lt_one⟩,fun e => by contradiction⟩
  | keep q ih => exact ih r.2 b.2 h
  | fix t q ih =>
    rw [scalar] at h
    have ha : cell r.1 b.1 t ≠ 0 := fun e => h (by rw [e,Int.zero_mul])
    have hb : scalar q r.2 b.2 ≠ 0 := fun e => h (by rw [e,Int.mul_zero])
    obtain ⟨hp,hn⟩ := ih r.2 b.2 hb
    simp only [jumps,inside,base,scalar]
    rcases entry _ _ _ ha with ⟨et,es,he⟩|⟨et,hs,he⟩
    · rw [ite_eq_left (And.intro et es)]
      exact ⟨fun e => by omega,fun e => Int.mul_neg_of_neg_of_pos he (hp (by omega)).2⟩
    rw [ite_eq_right he]
    have u (g : Nat) : (if decide (b.1.hit r.1 = 0) = t then g else 0) = g :=
      ite_eq_left et
    exact ⟨fun e => ⟨(u _).trans (hp e).1,Int.mul_pos hs (hp e).2⟩,
      fun e => Int.mul_neg_of_pos_of_neg hs (hn e)⟩

end Ternary.Whydah
