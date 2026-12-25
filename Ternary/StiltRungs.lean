import Ternary.StiltRate

/-! Equality patterns for all five low degrees. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora
variable {B : List (Box 5)}
variable {b c j p K : Nat} {x y z : Z → Nat} {u v w : Z}

theorem Sheet.zero (f : Sheet b c 0 p K x y z) :
    9≤b+2*p ∧ 150≤8*K+6*b+4*c ∧
    (150=8*K+6*b+4*c → b+2*p=9 ∧ ∀ v, y v=3 ∧ z v=8) := by
  have h (v) := (f.get v).zero (Nat.eq_zero_of_le_zero (f.cap v).1)
  have := (h 0).1; have := (h 1).1; have := (h 2).1; have := f.ys
  refine ⟨by omega,by have := f.low (by decide); omega,fun e => ?_⟩
  have q (v) : y v=3 ∧ z v=8 := by
    have := (f.cap v).1
    have g := f.tight (by decide) (by omega) v
    unfold basic at g; omega
  exact ⟨by have := q 0; have := q 1; have := q 2; omega,q⟩

theorem Sheet.at_two (f : Sheet b c 2 p K x y z)
    (e : 8*(2+K)+6*b+4*c≤150) : b+2*p=17 ∧ 8+2*p≤c+K := by
  have a (v) : (x v=0 ∧ y v=3 ∧ 8+2*p≤c+K) ∨ (x v=2 ∧ y v=6) := by
    have r := f.cap v
    have w := f.tight (by decide) e v; unfold basic at w; omega
  have := a 0; have := a 1; have := a 2
  have := f.xs; have := f.ys; omega

theorem Sheet.j3 (f : Sheet b c 3 p K x y z) (v : Z) : x v=2 := by
  have r (w) : x w≤2 := by have := (f.cap w).1; have := (f.get w).even; omega
  have := f.xs; have := r 0; have := r 1; have := r 2
  rcases three v with rfl|rfl|rfl <;> omega

theorem Sheet.at_three (f : Sheet b c 3 p K x y z)
    (e : 8*(3+K)+6*b+4*c≤150) : b+2*p=21 := by
  have a (v) : y v=6 := by
    have := f.j3 v
    have w := f.tight (by decide) e v; unfold basic at w; omega
  have := a 0; have := a 1; have := a 2; have := f.ys; omega

theorem Sheet.at_four (f : Sheet b c 4 p K x y z)
    (e : 8*(4+K)+6*b+4*c≤150) : (b+2*p=13 ∧ 8+2*p≤c+K) ∨ b+2*p=19 := by
  have a (v) : (x v=0 ∧ y v=3 ∧ 8+2*p≤c+K) ∨
      (x v=2 ∧ y v=6) ∨ (x v=4 ∧ y v=3) := by
    have r := f.cap v
    have w := f.tight (by decide) e v; unfold basic at w; omega
  have := a 0; have := a 1; have := a 2; have := f.xs; have := f.ys; omega

theorem Sheet.j5 (f : Sheet b c 5 p K x y z) (v : Z) : x v=2 ∨ x v=4 := by
  have r (w) : x w=0 ∨ x w=2 ∨ x w=4 := by
    have := (f.cap w).1; have := (f.get w).even; omega
  have := f.xs; have := r 0; have := r 1; have := r 2
  rcases three v with rfl|rfl|rfl <;> omega

theorem Sheet.at_five (f : Sheet b c 5 p K x y z)
    (e : 8*(5+K)+6*b+4*c≤150) : b+2*p=17 := by
  have a (v) : (x v=2 ∧ y v=6) ∨ (x v=4 ∧ y v=3) := by
    have := f.j5 v
    have w := f.tight (by decide) e v; unfold basic at w; omega
  have := a 0; have := a 1; have := a 2; have := f.xs; have := f.ys; omega

end Ternary.Stilt
