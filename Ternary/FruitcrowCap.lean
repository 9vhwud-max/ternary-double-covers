import Ternary.FruitcrowFixed

/-! At least one pair position gives a factor two instead of three. -/
namespace Ternary.Fruitcrow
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

theorem free_small {s : Pattern d} (p : DoubleSide L) (h : fits (Row L) s)
    (g : flatTail s=true) (z : Pattern d) :
    sumAt z (cut (firstBit L) (some 0))+sumAt z (cut (firstBit L) (some 1))+
      sumAt z (cut (firstBit L) (some 2))≤2 := by
  have k (a : Fin 3) : sumAt z (cut (firstBit L) (some a))=
      cut (firstBit L) (some a) (fullStar d) := by
    rw [low_child]
    exact flat_test (sub_fits h (crop_row _ _)) g z
  have r : cut (firstBit L) none=(fun _ => 0) := by
    rw [low_child,pair_nil p]
    funext w;simp [firstBit,sheet,low]
  have t := sum_even L (fullStar d)
  simp only [Greylag.four,r] at t
  have b (a : Fin 3) : cut (firstBit L) (some a) (fullStar d)≤1 := digit _ _
  have := b 0;have := b 1;have := b 2
  rw [k,k,k];omega

theorem bound {s : Pattern d} (h : fits A s) (z : Pattern d) :
    sumAt z (firstBit A)≤cap s z := by
  induction d with
  | zero => exact digit _ _
  | succ d ih =>
    rw [fits] at h
    have g := h.1
    cases e : s.1 with
    | false =>
      simp only [e,Bool.false_eq_true,ite_false] at g
      obtain ⟨v,p⟩ := g
      rw [fixed_sum p,cap]
      simp only [e,Bool.not_false,ite_true];exact ih h.2 _
    | true =>
      simp only [e,ite_true] at g
      rw [sumAt,cap]
      simp only [e,Bool.not_true,Bool.false_eq_true,ite_false]
      cases q : z.1 with
      | false =>
        simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false,low_child,pair_nil g]
        have x : firstBit ([] : List (Box d))=(fun _ => 0) := by
          funext w;simp [firstBit,sheet,low]
        rw [x,sum_unit,Nat.mul_zero];exact Nat.le_refl 0
      | true =>
        simp only [Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
        split
        · next t => exact free_small g h.2 t z.2
        have v (a : Fin 3) : sumAt z.2 (cut (firstBit A) (some a))≤cap s.2 z.2 := by
          rw [low_child];exact ih (sub_fits h.2 (crop_row _ _)) _
        have := v 0;have := v 1;have := v 2;omega

end Ternary.Fruitcrow
