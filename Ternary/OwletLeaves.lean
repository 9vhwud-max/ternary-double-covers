import Ternary.OwletCentre

/-! Bound the aggregate number of leaves with a single allowance at the origin. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

noncomputable def leaves (L : List (Item d)) (r : Point d) :=
  maskSum d (star L r)

theorem leaf_count (k : 2 ≤ d) (h : Punctured L r) :
    leaves L r ≤ d * flag (Origin L r) + (d-2) * size (Paid L r) := by
  have v (m : Word Bool d) : star L r m ≤
      d * flag (Origin L r) * flag (pop m = 0) + (d-2) * flag (Busy L r m) := by
    by_cases a : Center L r m
    · have e := full_star k h a
      by_cases c : pop m = 0
      · rw [show flag (Origin L r) = 1 from ite_eq_left ⟨m,c,a⟩,
          show flag (pop m = 0) = 1 from ite_eq_left c,Nat.mul_one,Nat.mul_one]
        omega
      have b : Busy L r m := ⟨a,by omega⟩
      have t := paying k h b
      rw [show flag (Busy L r m) = 1 from ite_eq_left b,Nat.mul_one]
      omega
    rw [empty_star a]
    exact Nat.zero_le _
  have t := mask_mono v
  rw [mask_add,grow,grow,only_zero,Nat.mul_one] at t
  exact Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_left _ (center_bound k h)) _)

noncomputable def spokes (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  sumI (fun i => flag (Leaf L r m i))

theorem recount (L : List (Item d)) (r : Point d) :
    maskSum d (spokes L r) = leaves L r :=
  mass_change (fun m i => flag (Leaf L r m i))

theorem spoke_yes (e : Leaf L r m i) (k : 2 ≤ d) (h : Punctured L r) :
    spokes L r m = 1 := by
  have v (j : Fin d) : flag (Leaf L r m j) = if j = i then 1 else 0 := by
    by_cases a : j = i
    · rw [a,ite_eq_left rfl];exact ite_eq_left e
    rw [ite_eq_right a];exact ite_eq_right (fun t => a (t.unique e k h))
  simp only [spokes,v,sumI_delta]

theorem spoke_no (e : ∀ i, ¬Leaf L r m i) : spokes L r m = 0 := by
  have v (j) : flag (Leaf L r m j) = 0 := ite_eq_right (e j)
  simp only [spokes,v,sumI_zero]

end Ternary.Owlet
