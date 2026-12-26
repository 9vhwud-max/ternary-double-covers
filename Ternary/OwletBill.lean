import Ternary.OwletOrdinary

/-! A population bound and a dichotomy at exact cost. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- Sharp tradeoff for a puncture with many ordinary boxes.
Only the origin can spend d leaves without a four-packet payment. -/
theorem sharpen (k : 2 ≤ d) (h : Punctured L r) :
    2^d ≤ L.length ∧
    ord L ≤ 2*d * flag (Origin L r) + d*(L.length-2^d) := by
  obtain ⟨_,f,g⟩ := bill k h
  have c := small_total k h
  have e := leaf_count k h
  have a : 2 * size (Paid L r) ≤ L.length - 2^d := by omega
  have b := Nat.mul_le_mul_left (d-2) a
  rw [Nat.mul_left_comm (d-2) 2,Nat.sub_mul d 2 (L.length-2^d)] at b
  have t := Nat.mul_le_mul_right (L.length-2^d) k
  rw [Nat.mul_assoc 2 d]
  omega

theorem allowance (k : 2 ≤ d) (h : Punctured L r) :
    ord L ≤ 2*d + d*(L.length-2^d) := by
  have p := small_flag (Origin L r)
  have t := Nat.mul_le_mul_left (2*d) p
  rw [Nat.mul_one] at t
  exact Nat.le_trans (sharpen k h).2 (Nat.add_le_add_right t _)

theorem tight_free (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d) :
    thin L r = 0 ∧ size (Paid L r) = 0 ∧ ord L = 2*leaves L r := by
  obtain ⟨a,b,c⟩ := bill k h
  have := small_total k h
  omega

theorem tight_shape (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d)
    (a : Center L r m) : pop m = 0 ∧ ∀ i, Leaf L r (other m i) i := by
  have g := (tight_free k h e).2.1
  constructor
  · by_cases q : pop m = 0
    · exact q
    have y := size_hit (show Busy L r m from ⟨a,by omega⟩)
    have := center_bound k h
    omega
  intro i
  rcases adjacent k h a i with v|v
  · exact v
  have := size_hit v
  omega

theorem origin_lower (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d)
    (o : Origin L r) : d ≤ leaves L r := by
  obtain ⟨m,_,a⟩ := o
  have v := (tight_shape k h e a).2
  have y (i) : flag (Leaf L r (other m i) i) = 1 := ite_eq_left (v i)
  have t := entry (star L r) m
  change sumI (fun i => flag (Leaf L r (other m i) i)) ≤ leaves L r at t
  simp only [y,Lapwing.sumI_const,Nat.mul_one] at t
  exact t

theorem tight (k : 2 ≤ d) (h : Punctured L r) (e : L.length = 2^d) :
    ord L = 0 ∨ ord L = 2*d := by
  have t := (tight_free k h e).2.2
  have a := (sharpen k h).2
  rw [e,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at a
  unfold flag at a
  split at a
  · next p =>
    have := origin_lower k h e p
    omega
  omega

end Ternary.Owlet
