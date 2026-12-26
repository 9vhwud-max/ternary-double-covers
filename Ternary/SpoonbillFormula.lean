import Ternary.SpoonbillInk

/-! Summation gives the exact colour comparison. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

variable {x : Tile α}

/-- An exact expression for the difference of two colours. -/
theorem formula {p t : Bool} (h : Tournament T)
    (m : bit D J = true) (n : bit D K = true) (f : Kind T J p) (g : Kind T K t)
    (u : Meets (tileAt D T J) x) (v : Meets (tileAt D T K) x) :
    Bool.xor (Bool.xor (orth D J (target x)) (orth D K (target x))) (!orth D J K) =
      (Bool.xor p t && orth D J K) := by
  rw [← odd_pair h m n]
  unfold orth
  rw [← parity_xor,← parity_xor,← parity_xor,← parity_and]
  exact parity_congr _ (fun i _ => local_eq h f g u v i)

theorem same (h : Tournament T) (s : Safe T (Ink x))
    (a : keep D T J = true) (b : keep D T K = true)
    (nj : J ≠ empty α) (nk : K ≠ empty α)
    (u : Meets (tileAt D T J) x) (v : Meets (tileAt D T K) x)
    (e : orth D J (target x) = orth D K (target x)) : J = K := by
  have r := Good.of_hit h s a u
  have q := Good.of_hit h s b v
  obtain ⟨p,f⟩ := r.shape nj
  obtain ⟨t,g⟩ := q.shape nk
  have z := formula h (h.odd a nj) (h.odd b nk) f g u v
  rw [e] at z
  have m : orth D J K = true ∧ p = t := by
    cases i : orth D J K <;> cases p <;> cases t <;> simp [i] at z ⊢
  rw [← m.2] at g
  exact collision r q s (inked u) (inked v) f g m.1

theorem constant {b : Bool} (h : Tournament T) (k : keep D T J = true)
    (nj : J ≠ empty α) (u : Meets (tileAt D T J) x) (v : Meets (endpt b) x) :
    orth D J (target x) = b := by
  have e (i : α) : (J i && target x i) = (b && J i) := by
    cases p : J i
    · simp
    · simp [agree v (show endpt b i = some b by rfl) (inked u _ p)]
  have odd := h.odd k nj
  unfold bit at odd
  unfold orth
  rw [parity_congr _ (fun i _ => e i),parity_and,odd]
  simp

end Ternary.Spoonbill
