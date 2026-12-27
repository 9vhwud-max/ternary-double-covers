import Ternary.OystercatcherCore

namespace Ternary.Oystercatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Projection
variable {d n a b : Nat} {L E R S : List (Box d)} {p : Query d}

/-! Recover uniform measure from a dual product Projection.weight. -/

section
structure Reverse (T : Test n) (a b : Nat) where
  V : Probe → Cut → Nat
  J : Probe → Nat
  positive : ∀ q, 0 < Projection.four (V q)
  support : ∀ q z, J q ≤ T.W q z * V q z
  price : ∀ q, (if q.isSome then a else 1) * (T.M^(n+1)*2^n) * Projection.four (V q)^(n+1) ≤
      (if q.isSome then b else 1) * (T.D q * (16*J q)^(n+1))

variable {T : Test n} (g : Reverse T a b)

def cost (g : Reverse T a b) (p : Query d) := factors (fun q => Projection.four (g.V q)) p

theorem cost_pos (p : Query d) : 0<cost g p := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos (g.positive _) (ih p.2)

theorem support (p : Query d) (v : Window d) :
    factors g.J p ≤ Projection.weight T.W p v * Projection.weight g.V p v := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [factors,Projection.weight,Projection.weight]
    have := Nat.mul_le_mul (g.support p.1 v.1) (ih p.2 v.2)
    exact Nat.le_trans this (Nat.le_of_eq (by ac_rfl))

theorem compare (p : Query d) {U : Window d → Nat} (hu : Seen U E) :
    factors g.J p * census 1 1 U ^ 2 ≤
      census 1 1 (fun v => U v*Projection.weight T.W p v) * cost g p := by
  unfold cost
  rw [←census_weight g.V p]
  have ht := lift_holder (n:=1) (D:=factors g.J p) (by decide)
    U (fun v => U v*Projection.weight T.W p v) (Projection.weight g.V p)
    (fun v => by
      rcases hu v with hz|⟨hz,_⟩
      · simp [hz]
      simpa [hz] using support g p v)
  simpa only [Nat.pow_one] using ht

theorem compare_rate (p : Query d) :
    a^size p * (T.M^(n+1)*2^n)^d * cost g p^(n+1) ≤
      b^size p * (factors T.D p * (16^d*factors g.J p)^(n+1)) := by
  induction d with
  | zero => simp [size,factors,cost]
  | succ d ih =>
    have ht := Nat.mul_le_mul (g.price p.1) (ih p.2)
    have hc : cost g p = Projection.four (g.V p.1)*cost g p.2 := rfl
    rw [size,Nat.pow_succ _ d,hc,Nat.mul_pow (Projection.four (g.V p.1)),factors,factors,Nat.pow_succ 16 d,
      show 16^d*16*(g.J p.1*factors g.J p.2)=16*g.J p.1*(16^d*factors g.J p.2) by ac_rfl,
      Nat.mul_pow (16*g.J p.1)]
    by_cases hs : p.1.isSome = true
    · simp only [hs,ite_true] at ht ⊢
      rw [Nat.pow_succ a,Nat.pow_succ b]
      grind
    · simp only [hs,Bool.false_eq_true,ite_false,Nat.one_mul] at ht ⊢
      grind
end

/-! A signature bound on uniform mass. -/

section
variable {T : Test n}

/-- The unweighted size of an arbitrary set of windows marked by E
is controlled by its size and number of signatures, with no ambient
factor d+1. -/
theorem incidence (g : Reverse T a b) (hm : 0<T.M) (hn : 1≤n)
    (hr : Represents p E S) {U : Window d → Nat} (hu : Seen U E) :
    a^size p * (2^d)^n * census 1 1 U ^ (2*(n+1)) ≤
      b^size p * E.length^n * S.length * (4^d)^(2*(n+1)) := by
  have ht := Nat.mul_le_mul_right (census 1 1 U ^ (2*(n+1))) (compare_rate g p)
  rw [Nat.mul_pow _ _ d,Nat.pow_right_comm T.M,Nat.pow_right_comm 2,
    Nat.mul_pow (16^d),Nat.pow_mul] at ht
  have hc := Nat.pow_le_pow_left (compare g p hu) (n+1)
  rw [Nat.mul_pow,Nat.mul_pow] at hc
  have hw := weighted T hn hr hu
  have hs := Nat.mul_le_mul_left (b^size p*(16^d)^(n+1)*factors T.D p) hc
  have hi := Nat.mul_le_mul_right (b^size p*(16^d)^(n+1)*cost g p^(n+1)) hw
  rw [Nat.mul_pow (T.M^d) E.length] at hi
  have hz := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hm (n:=d)) (n:=n+1))
    (Nat.pow_pos (cost_pos g p) (n:=n+1))
  apply Nat.le_of_mul_le_mul_left _ hz
  rw [Nat.pow_mul, Nat.pow_mul (4^d),
    show (4^d)^2=16^d by rw [Nat.pow_right_comm],Nat.pow_succ (T.M^d)] at *
  grind

theorem touch_seen (E : List (Box d)) : Seen (Loon.touch E) E := by
  intro v
  unfold Loon.touch Plover.countAt
  split
  · exact Or.inl rfl
  · next hn =>
    right; refine ⟨rfl,?_⟩
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (Nat.pos_of_ne_zero hn))
    simpa only [units,List.mem_filter,decide_eq_true_eq] using
      (show ∃ s, s ∈ units E v from ⟨s,hs⟩)
end

end Ternary.Oystercatcher
