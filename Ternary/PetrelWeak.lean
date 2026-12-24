import Ternary.PetrelTotals

/-! The only cheap two-point child has no pairs and no line column of size one or two. -/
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


def weak (B : List (Box 5)) :=
  if C B 0=2 ∧ C B 1=6 ∧ C B 2=0 then 1 else 0

theorem low_two (h : Double B) (a : C B 0=2) :
    30≤price B+6*weak B ∧ 22≤premium B+4*weak B := by
  have p := paid h a
  have t := mod32 h
  have r := Avocet.two_four (by decide) h a
  unfold price premium weak
  split
  · omega
  by_cases x : C B 1=0
  · have := p.1 x; omega
  by_cases y : C B 1=2
  · have := p.2 y; omega
  by_cases z : C B 1=4
  · have := r z; omega
  omega

theorem low_four (h : Double B) (a : C B 0=4) :
    15≤price B ∧ 11≤premium B := by
  have p := Avocet.four_one h a
  have t := mod32 h
  unfold price premium
  by_cases x : C B 1=1
  · have := p x; omega
  omega

theorem weak_column (h : Double B) (w : weak B=1) (j : Fin 5) :
    Xi B j=0 ∨ 3≤Xi B j := by
  unfold weak at w
  split at w
  · next t =>
    have G : Base B := ⟨h,t.2.2,by omega⟩
    obtain ⟨k,hk⟩ := has_blank (G.enough (by decide))
    have := G.nonzero hk j; omega
  · contradiction

theorem weak_two (h : Double A) (m : 2≤lineSum A weak r₀) (z : Xi A u₀=0) :
    Xij A r₀ u₀=0 ∨ 3≤Xij A r₀ u₀ := by
  by_cases e : r₀=u₀
  · left; simp [e,Xij]
  by_cases p : 3≤Xij A r₀ u₀
  · exact .inr p
  have a (v : Z) :
      Y A r₀ u₀ v+Xij A r₀ u₀*weak (restrictList A r₀ v)≤Xij A r₀ u₀ := by
    have t := Y_cap A r₀ u₀ e v
    by_cases q : weak (restrictList A r₀ v)=1
    · obtain ⟨k,kp⟩ := two_cut A r₀ u₀ e v
      have := weak_column (restrict_double h r₀ v) q k
      rw [q,Nat.mul_one]; omega
    have g : weak (restrictList A r₀ v)=0 := by
      unfold weak at q ⊢; split at q
      · exact (q rfl).elim
      · next w => rw [ite_eq_right w]
    rw [g,Nat.mul_zero]; omega
  have g := Y_sum A r₀ u₀ e
  have t := Nat.mul_le_mul_left (Xij A r₀ u₀) m
  simp only [lineSum,sum3] at t
  rw [Nat.mul_add,Nat.mul_add] at t
  rw [sum3] at g
  have := a 0; have := a 1; have := a 2
  omega

end Ternary.Petrel
