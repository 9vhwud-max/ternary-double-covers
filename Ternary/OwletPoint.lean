import Ternary.OwletSwitch

/-! A regular cover with a single masked point at the root. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

def dot : {d : Nat} → Point d → Box d
  | 0, _ => ()
  | _+1, r => (.one r.1, dot r.2)

def tip (r : Point d) : Item d := (dot r, true)

/-- All remaining occurrences avoid matching singleton sides. -/
structure Punctured (L : List (Item d)) (r : Point d) : Prop where
  full : Covers (tip r :: L)
  clean : Bare L r

theorem dot_axis (r : Point d) (i : Fin d) : axis (dot r) i = .one (axis r i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih r.2 i

theorem dot_hit (r x : Point d) : hit (dot r) x = if x = r then 1 else 0 := by
  induction d with
  | zero =>
    rw [ite_eq_left (show x = r by rfl)]
    rfl
  | succ d ih =>
    have t : x = r ↔ x.1 = r.1 ∧ x.2 = r.2 := by
      constructor
      · intro p;rw [p];exact ⟨rfl,rfl⟩
      rintro ⟨p,q⟩
      exact Prod.ext p q
    simp only [dot,hit,Side.hit,ih,t]
    split <;> simp_all

theorem dot_score (r : Point d) (m : Word Bool d) :
    raw r (dot r) m = if pop m % 2 = 0 then 1 else -1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := structure_cell r.1 (.one r.1)
    rw [ite_eq_left rfl] at a
    rw [raw_cons,dot,pop]
    simp only [ih]
    cases e : m.1
    · simp [a.1]
    · simp only [a.2,ite_true,Int.neg_one_mul];split <;> split <;> omega

theorem sum_four (h : Punctured L r) (m : Word Bool d) :
    zsum L (bid r m) = if pop m % 2 = 0 then 0 else 4 := by
  have e := bid_total h.full r m
  rw [zsum_cons,show bid r m (tip r) = 2 * raw r (dot r) m by rfl,dot_score] at e
  split <;> split at e <;> omega

theorem legal (h : Punctured L r) (m : Word Bool d) (z : a ∈ L) :
    0 ≤ bid r m a ∧ bid r m a ≤ 4 := by
  have v (b) (t : b ∈ L) := clean_bid (h.clean b t) m
  have c := zsum_member v z
  rw [sum_four h] at c
  exact ⟨v a z,by split at c <;> omega⟩

theorem even_empty (h : Punctured L r) (e : pop m % 2 = 0) (z : a ∈ L) : bid r m a = 0 := by
  have u := (legal h m z).1
  have v := zsum_member (fun b t => (legal h m t).1) z
  rw [sum_four h,ite_eq_left e] at v
  omega

def freq (L : List (Item d)) (r : Point d) (m : Word Bool d) (g : Item d → Int) :=
  zsum L (fun a => g a * bid r m a)

theorem even_freq (h : Punctured L r) (e : pop m % 2 = 0) (g : Item d → Int) :
    freq L r m g = 0 := by
  apply z_zero
  intro b z
  rw [even_empty h e z,Int.mul_zero]

end Ternary.Owlet
