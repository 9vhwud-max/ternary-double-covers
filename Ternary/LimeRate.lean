import Ternary.LimeTable
import Ternary.LimeProfile
import Ternary.LimeChecker
import Ternary.LimeFree

/-! A recursive certificate for the second bit of any even list.
No constraint on point multiplicity other than parity is used. -/
namespace Ternary.Lime
open Lower Chart CometCore HaloAxis KiteFace KiteCore LimeTable
set_option maxHeartbeats 3200000

private theorem row (n f : Nat) (p q m : Fin 3 → Nat)
    (pos : ∀ v, 0 < p v) (eq : ∀ v, p v + m v + f = n + q v)
    (all : sum3 p + f = n) (one : sum3 q = f) :
    f+3 ≤ n ∧ sum3 m + f = 2*n ∧
      ∃ j, 3*(p j+q j) ≤ n ∧ ∀ v, 2 ≤ m v ∧ m v < n ∧ p j+q j+m v ≤ n+f := by
  have := pos 0; have := pos 1; have := pos 2
  have := eq 0; have := eq 1; have := eq 2
  unfold sum3 at *
  have k : ∃ j, p j+q j ≤ p 0+q 0 ∧ p j+q j ≤ p 1+q 1 ∧ p j+q j ≤ p 2+q 2 := by
    by_cases u : p 0+q 0 ≤ p 1+q 1 ∧ p 0+q 0 ≤ p 2+q 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1+q 1 ≤ p 2+q 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,l⟩ := k
  refine ⟨by omega,by omega,j,by omega,fun v => ?_⟩
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

private theorem add (T n f b W F S : Nat) (m B : Fin 3 → Nat)
    (small : n ≤ 12) (r : f+3 ≤ n) (a : sum3 m + f = 2*n)
    (j : 3*b ≤ n) (k : ∀ v, 2 ≤ m v ∧ m v < n ∧ b+m v ≤ n+f)
    (s : W = F + sum3 B) (h : F ≤ S + T*b)
    (u : 4*S ≤ T*rate f) (w : ∀ v, 4*B v ≤ T*rate (m v)) :
    4*W ≤ T*2*rate n := by
  have e := Nat.mul_le_mul_left T
    (step n (m 0) (m 1) (m 2) f b small (k 0) (k 1) (k 2) a r j)
  simp only [Nat.mul_add,Nat.mul_left_comm T 4,←Nat.mul_assoc T 2] at e
  have := w 0; have := w 1; have := w 2
  unfold sum3 at s;omega

theorem evenRate {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (small : A.length ≤ 12) : 4*CometCore.weight A ≤ 2^D*rate A.length := by
  induction D with
  | zero =>
    have t := LimeChecker.bound h (fun i => Fin.elim0 i)
    have := base _ small
    simp at t ⊢;omega
  | succ d ih =>
    by_cases ok : ∀ i : Fin (d+1), ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v
    · have := Nat.mul_le_mul_left (2^(d+1)) (base _ small)
      rw [Nat.mul_left_comm (2^(d+1)) 2] at this
      have := LimeChecker.bound h ok;omega
    have k : ∃ i : Fin (d+1), ∀ v, ∃ b ∈ A, axis b i = .omitOne v := by
      apply Classical.byContradiction;intro no
      refine ok (fun i => ?_)
      apply Classical.byContradiction;intro ng
      exact no ⟨i,fun v => Classical.byContradiction fun l =>
        ng ⟨v,fun b m e => l ⟨b,m,e⟩⟩⟩
    obtain ⟨i,hp⟩ := k
    obtain ⟨l,q,x,y⟩ := LimeProfile.general i hp
    obtain ⟨r,a,j,t,w⟩ := row A.length (total A (flag i)) (fun v => (hue A i v).length)
      (amount A i) (fun v => (restrictList A i v).length) l q x y
    rw [Nat.pow_succ]
    refine add _ _ _ _ _ _ _ _ (fun v => CometCore.weight (restrictList A i v))
      small r a t w (LimeHue.splitWeight A i) (LimeFree.pure h i j) ?_ ?_
    · have e := ih (LimeFree.evenSingles h i) (by rw [LimeProfile.singles];omega)
      rw [LimeProfile.singles] at e;exact e
    intro v
    exact ih (LimeProfile.fixed h i v) (Nat.le_trans (Nat.le_of_lt (w v).2.1) small)

end Ternary.Lime
