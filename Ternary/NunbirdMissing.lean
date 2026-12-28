import Ternary.NunbirdProfile

/-! Two missing pairs annihilate the second bit. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

theorem one_zero {z : Pattern d} (h : fits A s) (e : 1≤missed s z) :
    sumAt z (firstBit A)=0 := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rw [fits] at h
    have p := h.1
    rw [missed] at e
    split at p
    · next b =>
      rw [sumAt];split
      · next c =>
        simp only [c,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false] at e
        have q (a : Fin 3) := ih (sub_fits h.2 (crop_row A (some a))) e
        simp only [low_child,q,Nat.add_zero]
      unfold firstBit
      rw [free p,zero_sheet,sum_unit,Nat.mul_zero]
    next b =>
      obtain ⟨a,t⟩ := p
      rw [fixed_sum t]
      apply ih h.2
      simpa [Bool.eq_false_iff.mpr b] using e

theorem two_zero {z : Pattern d} (h : fits A s) (e : 2≤missed s z) :
    sumAt z (bit A)=0 := by
  change sumAt z (sheet A high)=0
  induction d with
  | zero => contradiction
  | succ d ih =>
    rw [fits] at h
    have p := h.1
    rw [missed] at e
    split at p
    · rw [sumAt];split
      · next c =>
        simp only [c,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false] at e
        have q (a : Fin 3) := ih (sub_fits h.2 (crop_row A (some a))) e
        simp only [fixed,q,Nat.add_zero]
      rw [free p,high_shift]
      exact one_zero h.2 (by split at e <;> omega)
    next b =>
      obtain ⟨a,t⟩ := p
      rw [singleton t _ high rfl]
      apply ih h.2
      simpa [Bool.eq_false_iff.mpr b] using e

end Ternary.Nunbird
