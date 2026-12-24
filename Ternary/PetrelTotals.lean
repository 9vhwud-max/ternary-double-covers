import Ternary.PetrelLower

/-! Two aggregate prices and their expressions in the original ranks. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem off_two (f : Fin 6 → Nat) {k : Nat} (rs : r₀≠s₀)
    (h : ∀ i, i≠r₀ → i≠s₀ → k≤f i) :
    4*k+f r₀+f s₀≤sumI f := by
  have p := without2 (fun _ => k) rs
  have g := without2 f rs
  have t : sumI (fun i => if i=r₀ ∨ i=s₀ then 0 else k)
      ≤ sumI (fun i => if i=r₀ ∨ i=s₀ then 0 else f i) := by
    apply sumI_mono; intro i
    split
    · exact Nat.le_refl _
    · next e => exact h i (fun x => e (.inl x)) (fun x => e (.inr x))
  rw [Wagtail.p_one] at p
  omega

theorem Fork.total (F : Fork A r₀ s₀) :
    632≤sumCuts price A ∧ 503≤sumCuts premium A := by
  have z (i) (ir : i≠r₀) (is' : i≠s₀) := blank_row F.double F.a (F.blank i ir is')
  have p := off_two (lineSum A price) F.rs (fun i ir is' => (z i ir is').1)
  have q := off_two (lineSum A premium) F.rs (fun i ir is' => (z i ir is').2)
  have := F.lower_row; have := F.upper_row
  change 632≤sumI (lineSum A price) ∧ 503≤sumI (lineSum A premium)
  omega

theorem rates (h : Double A) :
    sumCuts price A=20*C A 1+28*C A 2+18*C A 3 ∧
    4*sumCuts premium A+4500 =
      90*C A 0+160*C A 1+184*C A 2+144*C A 3+64*C A 4 := by
  have z : sumCuts gap A+828=sumCuts Skylark.weight A := by
    have g : sumCuts (fun B => gap B+46) A=sumCuts Skylark.weight A := by
      unfold sumCuts; apply congrArg sumI; funext i
      apply congrArg sum3; funext v
      exact gap_eq (restrict_double h i v)
    rw [cut_add,const_sum] at g
    exact g
  have w := Skylark.joint_weight h
  rw [←z] at w
  unfold price premium
  rw [cut_add,cut_mul,cut_mul,cut_add,cut_add,cut_mul,cut_mul,cut_mul]
  have c : sumCuts (fun B => C B 2) A=4*C A 2+6*C A 3 := all_axes A 2
  have b : sumCuts (fun B => C B 1) A=5*C A 1+4*C A 2 := all_axes A 1
  rw [c,b]
  omega

end Ternary.Petrel
