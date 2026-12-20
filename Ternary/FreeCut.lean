import Ternary.FreeGlobal

/-! Exact transport identity for arbitrary subsets of windows,
with directed payments across the cut separated from internal ones. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
open Dual Carrier
variable {p : Pair d} {C : List (Pair d)}
open Cascade
variable {K : Window d → Nat}

noncomputable def toward (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  sumI (fun i => bit L x i * K (put x i none))

noncomputable def incoming (L : List (Box d)) (K : Window d → Nat) :=
  subtotal (outside K) (toward L K)

noncomputable def outgoing (L : List (Box d)) (K : Window d → Nat) :=
  subtotal K (toward L (outside K))

noncomputable def reserve (L : List (Box d)) (K : Window d → Nat) (C : List (Pair d)) :=
  subtotal K (saved L) + subtotal K (rest L C) +
    6 * (subtotal K (roots L) - subtotal K (emptyAt L))

theorem exchange (cov : Double L) (bin : ∀ x, K x ≤ 1) :
    subtotal K (deg L) + incoming L K =
      3 * subtotal K (roots L) + outgoing L K := by
  have a := congrArg sumI (funext (fun i => weighted cov i K))
  have ex : subtotal K (roots L) = sumI (fun i => subtotal K (seed L i)) := by
    simp only [subtotal,roots,←sumI_mul]
    exact census_sumI 1 1 (fun i x => K x * seed L i x)
  rw [sumI_mul,←ex,←census_sumI 1 1 (fun i x => bit L x i * K (put x i none))] at a
  change 3 * subtotal K (roots L) = census 1 1 (toward L K) at a
  have q (x) : toward L K x + toward L (outside K) x = deg L x := by
    unfold toward deg; rw [←sumI_add]
    apply congrArg sumI; funext i
    rw [←Nat.mul_add]; unfold outside
    rw [Nat.add_sub_of_le (bin _),Nat.mul_one]
  have e : subtotal K (toward L K) + subtotal K (toward L (outside K)) = subtotal K (deg L) := by
    unfold subtotal
    rw [←census_add]
    simp only [←Nat.mul_add,q]
  have := partition bin (toward L K)
  unfold incoming outgoing; omega

theorem cut (cov : Double L) (idx : Index L C) (bin : ∀ x, K x ≤ 1) :
    6 * census 1 1 K + reserve L K C + 2 * outgoing L K =
      6 * subtotal K (count L) + 2 * subtotal K (fun x => total C (billAt L x)) +
        2 * incoming L K := by
  have e : subtotal K (emptyAt L) ≤ subtotal K (roots L) := by
    apply census_mono; intro x; apply Nat.mul_le_mul_left
    by_cases z : count L x = 0
    · obtain ⟨i,a,p⟩ := Cascade.starred cov z
      apply Nat.le_trans _ (sumI_ge (fun j => seed L j x) i)
      simp [emptyAt,z,seed,a,p]
    simp [emptyAt,z]
  have q := exchange cov bin
  have w := congrArg (subtotal K) (funext (window cov idx))
  simp only [subtotal,Nat.mul_add,Nat.mul_left_comm (K _) 2,Nat.mul_left_comm (K _) 6,
    Nat.mul_comm (K _) 6,census_add,census_mul] at w
  unfold reserve
  unfold subtotal at *
  dsimp only
  omega

theorem forced_import (cov : Double L) (idx : Index L C) (bin : ∀ x, K x ≤ 1)
    (poor : subtotal K (count L) ≤ census 1 1 K)
    (paid : 2 * subtotal K (fun x => total C (billAt L x)) ≤ reserve L K C) :
    3 * (census 1 1 K - subtotal K (count L)) + outgoing L K ≤ incoming L K := by
  have := cut cov idx bin; omega

end Ternary.Active.Refine.Foot.Offset.Free
