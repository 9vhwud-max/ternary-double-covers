import Ternary.RazorbillDual

/-! Only odd nonempty sets survive for tournaments. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

structure Tournament (T : α → α → Bool) : Prop where
  diag : ∀ a, T a a = false
  skew : ∀ {a b}, a ≠ b → T a b = !T b a

def bit (D : Base α) (J : Mask α) := parity D.axes J

variable {D : Base α} {T : α → α → Bool} {J : Mask α} {i j : α}

theorem bit_eq (D : Base α) (J : Mask α) : size D J % 2 = (bit D J).toNat :=
  parity_card _ _

theorem Tournament.reverse (h : Tournament T) (D : Base α) (J : Mask α) (i : α) :
    Bool.xor (back D T J i) (flow D T J i) = Bool.xor (bit D J) (J i) := by
  unfold back flow bit
  have u := parity_at D.nd (D.full i) J
  rw [← parity_xor]
  conv => rhs; arg 2; rw [← u]
  rw [← parity_xor]
  apply parity_congr
  intro j _
  by_cases g : j = i
  · subst j; simp [h.diag,dot]
  · rw [h.skew g]
    cases J j <;> cases T i j <;> simp [dot,g]

theorem Tournament.odd (h : Tournament T) (k : keep D T J = true) (ne : J ≠ empty α) :
    bit D J = true := by
  cases e : bit D J with
  | true => rfl
  | false =>
    apply False.elim
    apply ne
    apply dual D T k (fun _ hx => hx)
    intro i hi
    have u := h.reverse D J i
    rw [e,hi] at u
    rw [hi]
    cases v : back D T J i <;> cases p : flow D T J i <;> simp [v,p] at u ⊢

theorem Tournament.size_odd (h : Tournament T) (k : keep D T J = true)
    (ne : J ≠ empty α) : size D J % 2 = 1 := by
  rw [bit_eq,h.odd k ne]; rfl

theorem contains_dot (j : J i = true) : sub (dot i) J := by
  intro a e
  have m : a = i := of_decide_eq_true e
  rwa [m]

theorem sub_empty {X : Mask α} (g : sub X (empty α)) : X = empty α := by
  funext i
  cases e : X i
  · rfl
  · exact (g i e).symm

theorem no_two (h : Tournament T) (g : J i = true) (e : J j = true)
    (n : i ≠ j) (all : ∀ k, J k = true → k = i ∨ k = j) :
    keep D T J = false := by
  have u : J = plusMask (dot i) (dot j) := by
    funext k
    by_cases f : k = i
    · simp [f,g,plusMask,dot,n]
    by_cases p : k = j
    · simp [p,e,plusMask,dot,Ne.symm n]
    cases r : J k
    · simp [plusMask,dot,f,p]
    · exact False.elim ((all k r).elim f p)
  have a (i : α) : bit D (dot i) = true :=
    parity_single D.nd (D.full i) _ (by simp [dot])
  cases q : keep D T J
  · rfl
  · have t := h.odd q (by intro m; rw [m] at g; contradiction)
    rw [u] at t
    have p : bit D (plusMask (dot i) (dot j)) = Bool.xor (bit D (dot i)) (bit D (dot j)) :=
      parity_xor _ _ _
    rw [p,a,a] at t; contradiction

end Ternary.Razorbill
