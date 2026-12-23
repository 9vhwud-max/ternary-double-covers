import Ternary.BirchGraph

/-! How much excess is visible at the central axis? -/
namespace Ternary.Birch
open Lower Chart Joint Zinc
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Wren Xylem Support

variable {d : Nat} {L : List (Box d)} {s : Fin d} {f : Fin d → Fin d}

/-- Each row sees at most half the total defect. -/
theorem Charged.row (u : Charged L s f) (i : Fin d) :
    sumI (loss L s f i) + 2*(d-1) ≤ C L 2 := by
  have z : loss L s f i i = 0 := by simp [loss,Xij]
  have e := sumI_mono (fun j => show loss L s f i j +
      sumI (loss L s f i)*(if j=i then 1 else 0) ≤ sumI (loss L s f j) by
    by_cases t : j=i
    · simp [t,z]
    have sym : loss L s f i j = loss L s f j i := by
      unfold loss bill; rw [Xij_symm,Nat.add_comm (pick _ _ i j)]
    simp only [t,ite_false,Nat.mul_zero,Nat.add_zero,sym]
    exact sumI_ge (loss L s f j) i)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at e
  have := u.total
  omega

theorem Charged.hub (u : Charged L s f) :
    deg L s + 6*(d-1) ≤ 3*C L 2 := by
  have t := sumI_mono (fun j => show Xij L s j ≤ 3*loss L s f s j by
    have b := u.budget s j
    have z : pick s f s j = 0 := by simp [pick]
    unfold loss
    unfold bill spill at b
    unfold bill
    omega)
  rw [sumI_mul] at t
  have := u.row s
  unfold deg
  omega

theorem axis_cap {A : List (Box (d+1))} {p : Fin (d+1)} {g}
    (u : Charged A p g) (v) : C (restrictList A p v) 1 ≤ deg A p := by
  rw [← sumY]
  apply sumI_mono
  intro j
  by_cases e : p=j
  · simp [e,Y,Xij,total_const]
  have := Y_cap A p j e v
  rw [u.off j (Ne.symm e)] at this
  omega

theorem zero_or_eight {A : List (Box 4)} (cov : Double A) (m : A.length=22)
    (a : C A 0=2) : C A 1 = 0 ∨ C A 1 = 8 := by
  have x : C A 0 = c40 (table A) := (freq_zero A).symm
  have y : C A 1 = c41 (table A) := by
    simpa only [C,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero,ite_false,ite_true,
      show ¬0=1 by decide,show ¬2=1 by decide,show ¬3=1 by decide,show ¬4=1 by decide]
      using rank_table A (fun k => if k=1 then 1 else 0)
  have t := (Aster.exact_rank (rank (table A))).mp ⟨A,cov,m,rfl⟩
  simp only [Aster.profiles,rank,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
  omega

/-- With a nonzero spoke at least two sections must be larger than
22. With odd total spoke weight all three must be larger. -/
theorem centre_cost {A : List (Box 5)} {p : Fin 5} {g}
    (h : Double A) (a : C A 0 = 0) (b : C A 1 = 3) (c : C A 2 ≤ 10)
    (u : Charged A p g) (pos : 0 < deg A p) :
    68 ≤ size A p ∧ (deg A p % 2 = 1 → 69 ≤ size A p) := by
  have bound : deg A p ≤ 6 := by have := u.hub; omega
  have q (v) : C (restrictList A p v) 1 ≤ deg A p ∧
      C (restrictList A p v) 1 % 2 = 0 ∧
      22 ≤ (restrictList A p v).length ∧
      (0 < C (restrictList A p v) 1 → 23 ≤ (restrictList A p v).length) := by
    have t := centre_two h a u.centre v
    have z := axis_cap u v
    have m := all_faces h a b (by omega) p v
    have := low_parity (restrict_double h p v)
    have := zero_or_eight (restrict_double h p v) (a:=t)
    exact ⟨z,by omega,m,by omega⟩
  have := q 0
  have := q 1
  have := q 2
  have e := width1 A p
  simp only [size,sum3,b,u.centre] at e ⊢
  omega

end Ternary.Birch
