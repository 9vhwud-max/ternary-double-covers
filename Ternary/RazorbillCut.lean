import Ternary.RazorbillOdd

/-! A retained vertex set admits no one-way split. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

variable {D : Base α} {T : α → α → Bool} {J A B : Mask α}

def Split (J A B : Mask α) : Prop :=
  (∀ i, J i = Bool.xor (A i) (B i)) ∧ (∀ i, A i = true → B i = false)

def Beats (T : α → α → Bool) (A B : Mask α) : Prop :=
  ∀ i j, A i = true → B j = true → T i j = true

theorem Split.left (e : Split J A B) : sub A J := by
  intro i f; rw [e.1 i,e.2 i f,f]; rfl

theorem Split.right (e : Split J A B) : sub B J := by
  intro i f
  rw [e.1 i,f]
  cases q : A i
  · rfl
  · have x := e.2 i q; rw [f] at x; contradiction

theorem Split.inc (e : Split J A B) {i : α} (g : J i = true) :
    A i = true ∨ B i = true := by
  rw [e.1 i] at g
  cases u : A i <;> cases v : B i <;> simp [u,v] at g ⊢

theorem Tournament.turn {i j : α} (h : Tournament T) (v : T i j = true) :
    T j i = false := by
  have n : j ≠ i := by rintro rfl; simp [h.diag] at v
  rw [h.skew n,v]; rfl

theorem Beats.blank (f : Beats T A B) (h : Tournament T) (D : Base α)
    {i : α} (m : A i = true) : flow D T B i = false := by
  apply parity_off
  intro j _
  cases g : B j
  · simp
  · simp [h.turn (f _ _ m g)]

theorem Beats.solid (f : Beats T A B) (D : Base α)
    {i : α} (m : B i = true) : flow D T A i = bit D A := by
  apply parity_congr
  intro j _
  cases g : A j
  · simp
  · simp [f _ _ g m]

theorem Beats.no_back (f : Beats T A B) (h : Tournament T) (D : Base α)
    {i : α} (m : B i = true) : back D T A i = false := by
  apply parity_off
  intro j _
  cases g : A j
  · simp
  · simp [h.turn (f _ _ g m)]

/-- Every retained nonempty set is strongly connected, in the cut sense. -/
theorem Tournament.no_cut (h : Tournament T) (k : keep D T J = true)
    (e : Split J A B) (f : Beats T A B) : A = empty α ∨ B = empty α := by
  have q (i : α) : flow D T J i = Bool.xor (flow D T A i) (flow D T B i) := by
    have j : J = plusMask A B := funext e.1
    rw [j,flow_plus]
  cases p : bit D A
  · left
    apply dual D T k e.left
    intro i m
    rcases e.inc m with u|v
    · have a := h.reverse D A i
      rw [p,u] at a
      rw [q,f.blank h D u,u]
      cases y : back D T A i <;> cases z : flow D T A i <;> simp [y,z] at a ⊢
    · have x : A i = false := by
        cases t : A i
        · rfl
        · rw [e.2 _ t] at v; contradiction
      simp [f.no_back h D v,x]
  · right
    apply (keep_iff D T J).mp k
    rw [accept_iff]
    refine ⟨e.right,?_⟩
    intro i m
    rcases e.inc m with u|v
    · simp [f.blank h D u,e.2 _ u]
    · rw [q,f.solid D v,p,v]
      cases flow D T B i <;> rfl

end Ternary.Razorbill
