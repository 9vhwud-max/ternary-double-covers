import Ternary.PetrelPrices

/-! Keep the two centre prices separate before summing over directions. -/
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


def lineSum (A : List (Box 6)) (F : List (Box 5) → Nat) (i : Fin 6) :=
  sum3 (fun v => F (restrictList A i v))

theorem blank_row (h : Double A) (a : C A 0=0) (z : Xi A u₀=0) :
    108≤lineSum A price u₀ ∧ 87≤lineSum A premium u₀ := by
  have g (v) := free (restrict_double h u₀ v)
    (Nat.eq_zero_of_le_zero (Nat.le_trans (one_cut A u₀ v) (by rw [a,z]; decide)))
  have := g 0; have := g 1; have := g 2
  simp only [lineSum,sum3]; omega

theorem Fork.upper_row (F : Fork A r₀ s₀) :
    98≤lineSum A price s₀ ∧ 74≤lineSum A premium s₀ := by
  let B v := restrictList A s₀ v
  have u := F.upper
  have eq : first A s₀=(fun v => C (B v) 1) := funext (sumY A s₀)
  have p : sum3 (fun v => C (B v) 1)=2 := by rw [←eq]; exact u.2
  have one (v) : 66≤2*price (B v)+C (B v) 1 ∧ 26≤premium (B v)+2*C (B v) 1 := by
    have t := u.1 v
    rw [Harrier.src,eq] at t
    have w := sum3ge (fun v => C (B v) 1) v
    rw [p] at w
    have g := paid (restrict_double F.double s₀ v) t.1
    change C (B v) 0=2 ∧ C (B v) 1%2=0 at t
    change (C (B v) 1=0 → 11≤C (B v) 2 ∧ 13≤C (B v) 2+2*gap (B v)) ∧
      (C (B v) 1=2 → 8≤C (B v) 2) at g
    unfold price premium
    omega
  have := one 0; have := one 1; have := one 2
  change 98≤sum3 (fun v => price (B v)) ∧ 74≤sum3 (fun v => premium (B v))
  simp only [sum3] at p ⊢
  omega

theorem Fork.unit (F : Fork A r₀ s₀) (w : Z) (g : sources A r₀ w=2)
    (z : Y A r₀ s₀ w=0) : ∀ j, Xi (restrictList A r₀ w) j≤1 := by
  intro j
  obtain ⟨i,ir,k⟩ := Birch.pull r₀ j
  rw [← Zinc.one_eq A w ir k]
  by_cases e : i=s₀
  · rw [e,z]; decide
  have := F.reverse (F.blank i ir.symm e) w
  omega

end Ternary.Petrel
