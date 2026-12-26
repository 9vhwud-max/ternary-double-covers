import Ternary.YellowlegGradient

/-! Realizing the mean weighted absolute signed sum as an exact shortfall. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

def fluct (w : Nat → Nat) (d : Nat) :=
  total (Lapwing.group d) fun x => gap (signed w d x)

theorem abs_center (f : Field d) :
    mag (center (absF f)) =
      (total (Lapwing.group d) (fun x => gap (f x))) *
      (total (Lapwing.group d) (fun x => gap (f x))) := by
  simp [mag,gap,center,absF,total_const]

/-- Khintchine's lower bound, as an integer comparison. -/
theorem fluctuation (w : Nat → Nat) (d : Nat) :
    2^d*2^d*energy (row d) w ≤ 2*(fluct w d * fluct w d) := by
  have a := abs_energy (even_abs w d) _ (second w d) (gradient w d)
  rw [abs_center] at a
  exact a

theorem choice_eq (w : Nat → Nat) (x : G d) :
    2*loadAt w (chooseFan w d x) = total (row d) w + gap (signed w d x) := by
  rw [max_load,← signed_total w x]
  simp only [signed,gap]
  omega

theorem chosen_paid (w : Nat → Nat) {R : List (Box d)}
    (t : Double (deck (chooseFan w d) ++ R)) :
    2*paidAt (deck (chooseFan w d) ++ R) w + fluct w d = total (row d) w * 2^d := by
  have a := pinned t w
  have b := equal_sum (A:=Lapwing.group d) (fun x _ => choice_eq w x)
  simp only [total_scale,total_plus,total_const,group_size] at b
  unfold fluct
  omega

def exampleList (w : Nat → Nat) (d : Nat) :=
  deck (chooseFan w d) ++ fillOut (chooseFan w d)

theorem example_double (w : Nat → Nat) (d : Nat) : Double (exampleList w d) :=
  finish _ (any_color _)

theorem example_mem (w : Nat → Nat) (d : Nat) : face d ∈ exampleList w d := by
  simp [exampleList,deck]

/-- A single-row lower estimate cannot in general improve the
square-root scale even for an actual ordinary double cover. -/
theorem weighted_sharpness (w : Nat → Nat) (d : Nat) :
    let B := exampleList w d
    let loss := total (row d) w * 2^d - 2*paidAt B w
    Double B ∧ face d ∈ B ∧ matchesAt (home d) (face d) = 0 ∧
      loss = fluct w d ∧ 2^d*2^d*energy (row d) w ≤ 2*(loss*loss) := by
  have t := example_double w d
  have y : 2*paidAt (exampleList w d) w + fluct w d = total (row d) w * 2^d :=
    chosen_paid w t
  dsimp only
  refine ⟨t,example_mem w d,corner_reg d,by omega,?_⟩
  rw [show total (row d) w * 2^d - 2*paidAt (exampleList w d) w = fluct w d by omega]
  exact fluctuation w d

end Ternary.Yellowleg
