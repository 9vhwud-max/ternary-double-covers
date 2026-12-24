import Ternary.PetrelBank

/-! Two weak cuts at one centre force a three-for-two charge against the spare pairs. -/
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


def bid (A : List (Box 6)) (i j : Fin 6) :=
  if 2≤lineSum A weak i then Xij A i j else 0

theorem bid_gap (h : Double A) (z : Xi A u₀=0) (i : Fin 6) :
    bid A i u₀=0 ∨ 3≤bid A i u₀ := by
  unfold bid
  split
  · next t => exact weak_two h t z
  · omega

theorem bid_cap (A : List (Box 6)) (i j : Fin 6) : bid A i j≤Xij A i j := by
  unfold bid; split <;> omega

theorem Twin.off (F : Twin A r₀ s₀) (ir : u₀≠r₀) (is' : u₀≠s₀) :
    6+bid A r₀ u₀+bid A s₀ u₀ ≤ 3*sumI (tax A u₀) := by
  have z := F.blank u₀ ir is'
  have t := pay_row F.double F.a F.b z
  have p := sum_two_le (tax A u₀) F.rs
  have x := bid_cap A r₀ u₀; have y := bid_cap A s₀ u₀
  rw [show tax A u₀ r₀=Xij A u₀ r₀ by simp [tax,z,F.two],
      show tax A u₀ s₀=Xij A u₀ s₀ by simp [tax,z,F.three]] at p
  rw [Xij_symm A r₀ u₀] at x; rw [Xij_symm A s₀ u₀] at y
  have u := bid_gap F.double z r₀; have v := bid_gap F.double z s₀
  omega

theorem Twin.bound (F : Twin A r₀ s₀) :
    sumI (bid A r₀)+sumI (bid A s₀)≤6 := by
  have p (i) : 6+bid A r₀ i+bid A s₀ i ≤ 3*sumI (tax A i)+
      (6+Xij A r₀ s₀)*(if i=r₀ then 1 else 0)+(6+Xij A r₀ s₀)*(if i=s₀ then 1 else 0) := by
    by_cases ir : i=r₀
    · subst i
      have x := bid_cap A r₀ r₀; have y := bid_cap A s₀ r₀
      rw [Xij_symm A s₀ r₀] at y
      simp [Xij] at x
      rw [ite_eq_left rfl,ite_eq_right F.rs]; omega
    by_cases is' : i=s₀
    · subst i
      have x := bid_cap A s₀ s₀; have y := bid_cap A r₀ s₀
      simp [Xij] at x
      rw [ite_eq_right F.rs.symm,ite_eq_left rfl]; omega
    simp only [ir,is',ite_false,Nat.mul_zero,Nat.add_zero]
    exact F.off ir is'
  have g := sumI_mono p
  rw [sumI_add,sumI_add,Wagtail.p_one,sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,
    sumI_delta,sumI_delta] at g
  have a := two_bank F.double F.rs (by rw [F.two]; decide) (by rw [F.three]; decide)
  rw [F.c] at a
  omega

end Ternary.Petrel
