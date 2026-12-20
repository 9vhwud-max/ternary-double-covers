import Ternary.HardFaces

/-! Two complementary ways to bill a mixed four-by-four table.
Units are sixteenths: a full ordinary row pays 21 per cell, a
clean cell pays 22, and a cell with an uncontrolled star pays 0. -/
namespace Ternary.Active.Refine.Cascade.Pair
open Chart Lower
open scoped Classical

def grid (f : Cut → Cut → Nat) := sum4 (fun u => sum4 (f u))

def fee (u v : Cut) (r c : Nat) :=
  if u = none then (if c = 1 ∨ (v = none ∧ r = 1) then 22 else 0) else r

private theorem grid_mono {f g : Cut → Cut → Nat} (h : ∀ u v, f u v ≤ g u v) :
    grid f ≤ grid g := by
  have mono {s t : Cut → Nat} (a : ∀ u, s u ≤ t u) : sum4 s ≤ sum4 t :=
    Nat.add_le_add (a none) (Nat.add_le_add (Nat.add_le_add (a (some 0)) (a (some 1))) (a (some 2)))
  exact mono (fun u => mono (h u))

private theorem grid_add (f g : Cut → Cut → Nat) :
    grid (fun u v => f u v + g u v) = grid f + grid g := by
  simp only [grid,sum4,sum3]; omega

private theorem grid_swap (f : Cut → Cut → Nat) :
    grid (fun u v => f v u) = grid f := by
  simp only [grid,sum4,sum3]; omega

private theorem cross_volume (p q : Cut → Nat) (F : Cut → Cut → Nat)
    (hp : ∀ u, p u ≤ 1) (hq : ∀ v, q v ≤ 1)
    (r : ∀ u v, p u ≤ F u v) (c : ∀ u v, q v ≤ F u v) :
    4*(sum4 p+sum4 q) ≤ grid F + sum4 p * sum4 q := by
  have step (u v) : p u + q v ≤ F u v + p u * q v := by
    have := hp u; have := hq v
    rcases (show p u = 0 ∨ p u = 1 by omega) with a|a <;>
      simp only [a,Nat.zero_mul,Nat.one_mul] <;> have := r u v <;> have := c u v <;> omega
  have h := grid_mono step
  rw [grid_add,grid_add] at h
  have eq : grid (fun u v => p u * q v) = sum4 p * sum4 q := by
    simp only [grid,sum4,sum3,Nat.add_mul,Nat.mul_add]; omega
  rw [eq] at h
  have l : grid (fun u _ => p u) + grid (fun _ v => q v) = 4*(sum4 p+sum4 q) := by
    simp only [grid,sum4,sum3]; omega
  rwa [l] at h

private theorem total_fee (p q : Cut → Nat) (hq : ∀ v, q v ≤ 1) :
    grid (fun u v => fee u v (p u) (q v)) =
      4 * sum3 (fun a => p (some a)) + 22 * sum3 (fun a => q (some a)) +
      (if q none = 1 ∨ p none = 1 then 22 else 0) := by
  have e (a : Fin 3) : fee none (some a) (p none) (q (some a)) = 22*q (some a) := by
    have := hq (some a)
    simp only [fee,ite_true,reduceCtorEq,false_and,or_false]
    split <;> omega
  have o : fee none none (p none) (q none) =
      (if q none = 1 ∨ p none = 1 then 22 else 0) := by simp [fee]
  have z (a : Fin 3) (v) : fee (some a) v (p (some a)) (q v) = p (some a) := rfl
  simp only [grid,sum4,sum3,e,o,z]
  omega

private theorem numbers {a b s t n : Nat} (l : s ≤ 1) (m : t ≤ 1)
    (p : s+a ≤ 2) (q : t+b ≤ 2) (u : 4*(s+a+(t+b)) ≤ n + (s+a)*(t+b)) :
    26*(a+b)+(if t = 1 ∨ s = 1 then 44 else 0) ≤ 11*n := by
  rcases (show s+a=0 ∨ s+a=1 ∨ s+a=2 by omega) with e|e|e <;>
    rw [e] at u <;> split <;> omega

theorem estimate (p q : Cut → Nat) (F : Cut → Cut → Nat)
    (hp : ∀ u, p u ≤ 1) (hq : ∀ v, q v ≤ 1)
    (r : ∀ u v, p u ≤ F u v) (c : ∀ u v, q v ≤ F u v)
    (pr : sum4 p ≤ 2) (pc : sum4 q ≤ 2) :
    grid (fun u v => fee u v (p u) (q v)) + grid (fun u v => fee v u (q v) (p u)) ≤
      11 * grid F := by
  rw [grid_swap (fun v u => fee v u (q v) (p u)),total_fee p q hq,total_fee q p hp]
  have h := numbers (hp none) (hq none) pr pc (cross_volume p q F hp hq r c)
  split <;> split <;> split at h <;> omega

end Ternary.Active.Refine.Cascade.Pair
