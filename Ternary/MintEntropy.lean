import Ternary.MintEntropyRow
import Ternary.LimeProfile
import Ternary.LimeChecker
import Ternary.LimeFreeBase

/-! A uniform estimate in all dimensions for lists of arbitrary even multiplicity. -/
namespace Ternary.MintEntropy
open Lower Chart CometCore HaloAxis KiteFace KiteCore
set_option maxHeartbeats 3600000

private theorem chooseRow (k n f : Nat) (r q m : Fin 3 → Nat)
    (pos : ∀ v, 0 < r v) (eq : ∀ v, r v + m v + f = n + q v)
    (all : sum3 r + f = n) (one : sum3 q = f) (small : n ≤ 2^k) :
    f ≤ 2^k ∧ (∀ v, m v ≤ 2^k) ∧
      ∃ j, f+cost k f+2*(r j+q j)+sum3 (fun v => m v+cost k (m v)) ≤ 2*(n+cost k n) := by
  have := pos 0;have := pos 1;have := pos 2
  have := eq 0;have := eq 1;have := eq 2
  unfold sum3 at *
  have a : ∃ j, r j+q j ≤ r 0+q 0 ∧ r j+q j ≤ r 1+q 1 ∧ r j+q j ≤ r 2+q 2 := by
    by_cases u : r 0+q 0 ≤ r 1+q 1 ∧ r 0+q 0 ≤ r 2+q 2
    · exact ⟨0,by omega⟩
    by_cases t : r 1+q 1 ≤ r 2+q 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,x,y,z⟩ := a
  refine ⟨by omega,?_,j,?_⟩
  · intro v
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  have := row n f (m 0) (m 1) (m 2) _ _ _ _ _ _ _ k x y z (eq 0) (eq 1) (eq 2) all one
    (by omega) small
  dsimp only
  omega

private theorem combine (T W F S n f t k : Nat) (m B : Fin 3 → Nat)
    (h : f+cost k f+2*t+sum3 (fun v => m v+cost k (m v)) ≤ 2*(n+cost k n))
    (e : W = F + sum3 B) (p : F ≤ S + T*t)
    (a : 2*S ≤ T*(f+cost k f)) (w : ∀ v, 2*B v ≤ T*(m v+cost k (m v))) :
    2*W ≤ T*2*(n+cost k n) := by
  have z := Nat.mul_le_mul_left T h
  simp only [sum3,Nat.mul_add,Nat.mul_left_comm T 2] at z
  rw [Nat.mul_assoc T 2,Nat.mul_left_comm T 2]
  have := w 0;have := w 1;have := w 2
  simp only [Nat.mul_add] at *
  unfold sum3 at e
  omega

theorem potential {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (k : Nat) (small : A.length ≤ 2^k) :
    2*CometCore.weight A ≤ 2^D*(A.length+cost k A.length) := by
  induction D with
  | zero =>
    have t := LimeChecker.bound h (fun i => Fin.elim0 i)
    rw [Nat.mul_add];omega
  | succ d ih =>
    by_cases ok : ∀ i : Fin (d+1), ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v
    · have := LimeChecker.bound h ok
      rw [Nat.mul_add];omega
    have u : ∃ i : Fin (d+1), ∀ v, ∃ b ∈ A, axis b i = .omitOne v := by
      apply Classical.byContradiction;intro no
      refine ok (fun i => ?_)
      apply Classical.byContradiction;intro ng
      exact no ⟨i,fun v => Classical.byContradiction fun l =>
        ng ⟨v,fun b m e => l ⟨b,m,e⟩⟩⟩
    obtain ⟨i,hp⟩ := u
    obtain ⟨l,q,x,y⟩ := LimeProfile.general i hp
    obtain ⟨r,a,j,t⟩ := chooseRow k A.length (total A (flag i)) (fun v => (hue A i v).length)
      (amount A i) (fun v => (restrictList A i v).length) l q x y small
    rw [Nat.pow_succ]
    refine combine _ _ _ _ _ _ _ _ _ (fun v => CometCore.weight (restrictList A i v))
      t (LimeHue.splitWeight A i) (LimeFree.pure h i j) ?_ ?_
    · have e := ih (LimeFree.evenSingles h i) (by rw [LimeProfile.singles];exact r)
      rw [LimeProfile.singles] at e;exact e
    intro v
    exact ih (LimeProfile.fixed h i v) (a v)

theorem bound {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (k : Nat) (small : A.length ≤ 2^k) :
    2*CometCore.weight A ≤ 2^D*((k+1)*A.length) := by
  apply Nat.le_trans (potential h k small)
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.one_mul]
  have := ceiling k A.length small
  omega

end Ternary.MintEntropy
