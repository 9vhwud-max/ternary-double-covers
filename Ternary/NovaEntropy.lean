import Ternary.NovaCover
import Ternary.MintEntropy

/-! The dyadic potential also pays for the union of the second bit and
ordinary marks. No choice of a tricolour axis is needed. -/
namespace Ternary.NovaEntropy
open Lower Chart HaloAxis KiteFace HaloLiftAxis
set_option maxHeartbeats 2800000
variable {d : Nat}

/-- The old dispersion inequality pays the minimum pair class on
*any* axis, including an axis with a missing pair class. -/
theorem charge (A : List (Box (d+1))) (i : Fin (d+1)) (k : Nat)
    (pos : 0 < A.length) (small : A.length ≤ 2^k) :
    ∃ v, MintEntropy.cost k (singles A i).length + 2*(hue A i v).length +
      sum3 (fun j => MintEntropy.cost k (restrictList A i j).length) ≤
      2*MintEntropy.cost k A.length := by
  let p (v) := (hue A i v).length
  have a : ∃ v, p v ≤ p 0 ∧ p v ≤ p 1 ∧ p v ≤ p 2 := by
    by_cases l : p 0 ≤ p 1 ∧ p 0 ≤ p 2
    · exact ⟨0,by omega⟩
    rcases Nat.le_total (p 1) (p 2) with u|u
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
  obtain ⟨v,l,m,n⟩ := a
  have b := LimeCore.split A i
  simp only [LimeFree.hueSize,sum3] at b
  refine ⟨v,?_⟩
  rw [LimeProfile.singles]
  have e := LimeProfile.balance A i
  exact MintEntropy.row _ _ _ _ _ _ _ _ _ _ _ _ k
    (Nat.le_trans l (Nat.le_add_right _ _)) (Nat.le_trans m (Nat.le_add_right _ _))
    (Nat.le_trans n (Nat.le_add_right _ _)) (e 0) (e 1) (e 2)
    b (KiteCore.classLength A i) pos small

theorem potential {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (k : Nat) (small : A.length ≤ 2^k) :
    2*NovaCover.weight A ≤ 2^D*(A.length+MintEntropy.cost k A.length) := by
  induction D with
  | zero =>
    exact Nat.le_trans (NovaCover.checker h (fun i => Fin.elim0 i))
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  | succ d ih =>
    by_cases z : A=[]
    · subst A
      exact Nat.le_trans (NovaCover.checker h (fun _ => ⟨0,by simp⟩))
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    obtain ⟨v,e⟩ := charge A 0 k (Nat.pos_of_ne_zero fun e => z (List.length_eq_zero_iff.mp e)) small
    have lengths := NovaCover.lengths A 0
    have w := Nat.mul_le_mul_left (2^d) (Nat.add_le_add (Nat.le_of_eq lengths) e)
    have f := NovaCover.charge h 0 v
    have s := ih (LimeFree.evenSingles h 0) (by
      rw [LimeProfile.singles,←KiteCore.classLength]
      exact Nat.le_trans (KiteCore.countCap A 0) small)
    have r (j) := ih (LimeProfile.fixed h 0 j) (by
      unfold restrictList;rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) small)
    have := r 0;have := r 1;have := r 2
    rw [NovaCover.split A 0,Nat.pow_succ,Nat.mul_assoc]
    simp only [sum3,Nat.mul_add,Nat.mul_left_comm (2^d) 2] at *
    omega

theorem bound {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (k : Nat) (small : A.length ≤ 2^k) :
    2*NovaCover.weight A ≤ 2^D*((k+1)*A.length) := by
  refine Nat.le_trans (potential h k small) (Nat.mul_le_mul_left _ ?_)
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm A.length]
  exact Nat.add_le_add_right (MintEntropy.ceiling k A.length small) _

end Ternary.NovaEntropy
