import Ternary.BridgeDeep

/-! Two distinct return arrows witnessed by actual star-hole crossings. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {c : Window d}

/-- The changes in both directions are witnessed at the same crossing
of two lines, both with a star hole, not merely somewhere in the graph. -/
def reciprocal (L : List (Box d)) (c : Window d) (i j : Fin d) :=
  i ≠ j ∧ axis c j ≠ none ∧ changes L i j ∧ changes L j i ∧
    ∃ u, earlyLine L j (put c i u) ∧ 0 < count L (put c i u) ∧
      field L j c % 2 = 0 ∧ field L j (put c i u) % 2 = 1 ∧
      field L i (put c i u) % 2 = 1 ∧
      count L (put (put c i u) j none) = 0 ∧
      field L i (put (put c i u) j none) % 2 = 0

private theorem cross_one (h : Double L) (s : deep L i c) (ij : i ≠ j)
    (u : Cut) (line : earlyLine L j (put c i u)) : reciprocal L c i j := by
  have hi := s.1.1.1
  have z := s.1.1.2.1
  have hip := keep hi u
  have hj := line.1.1
  have onj := hj.1.1
  have oni := hip.1.1
  have sta := early_star h line
  have offj : field L j c % 2 = 0 := by
    have ne : field L j c % 2 ≠ 1 := fun e => ij (s.1.2.2 j e).symm
    omega
  have offi : field L i (put (put c i u) j none) % 2 = 0 := by
    have ne : field L i (put (put c i u) j none) % 2 ≠ 1 := fun e => ij (sta.2 i e)
    omega
  have pos : 0 < count L (put c i u) := by
    have e := odd_unique h i c hi.1.1
    have neq : axis c i ≠ u := by
      intro eq
      rw [←eq,put_back] at onj
      omega
    rw [s.1.2.1] at neq
    have en : emptyAt L (put c i none) = 1 := by rw [←s.1.2.1,put_back,emptyAt,ite_eq_left z]
    have eu : emptyAt L (put c i u) = 0 := by
      cases u with
      | none => contradiction
      | some a =>
        simp only [allAt,sum4,sum3] at e
        rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with t|t|t <;> subst a <;> omega
    unfold emptyAt at eu
    split at eu <;> omega
  have lit := early_letter h line (Nat.ne_of_gt pos)
  rw [axis_put_other _ _ _ _ ij] at lit
  exact ⟨ij,lit,⟨c,u,hi.1.1,by omega⟩,⟨put c i u,none,onj,by omega⟩,
    u,line,pos,offj,onj,oni,sta.1,offi⟩

private def TooFew (L : List (Box d)) (i : Fin d) (c : Window d) (a : Fin d) :=
  ∀ j, reciprocal L c i j → j=a

private theorem notFew (h : Double L) (s : deep L i c) (a : Fin d) :
    ¬TooFew L i c a := by
  classical
  intro few
  have hi := s.1.1.1
  have z := s.1.1.2.1
  have vox (j) : allAt i (beam L j) c ≤ 4*vote L c j + 2*rival L i c j := by
    have r (u) : beam L j (put c i u) ≤ vote L (put c i u) j := by
      by_cases e : earlyLine L j (put c i u)
      · simp [beam,e,vote,e.1.1]
      simp [beam,e]
    apply Nat.le_trans _ (voice c hi z j)
    have := r none
    have := r (some 0)
    have := r (some 1)
    have := r (some 2)
    simp only [allAt,sum4,sum3]
    omega
  have bound (j) : allAt i (beam L j) c ≤
      4*(if j=i then 1 else 0) + 2*(if j=a then 1 else 0) := by
    have e := vox j
    by_cases ij : i=j
    · subst j
      simp [vote,hi,rival,hi.1.1] at e
      simp; omega
    have no : ¬serves L j c := fun hj => ij (s.1.2.2 j hj.1.1).symm
    simp [vote,no] at e
    by_cases ja : j=a
    · have upper : rival L i c j ≤ 1 := by unfold rival; split <;> omega
      simp [ja] at *
      omega
    have zero (u) : beam L j (put c i u) = 0 :=
      ite_eq_right (fun line => ja (few j (cross_one h s ij u line)))
    simp [allAt,sum4,sum3,zero]
  have b := sumI_mono bound
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta] at b
  have low := s.2.2.1
  simp only [allAt,sum4,sum3,beams,sumI_add] at b low
  omega

theorem two_reciprocal (h : Double L) (s : deep L i c) :
    ∃ j k, j ≠ k ∧ reciprocal L c i j ∧ reciprocal L c i k := by
  have first : ∃ j, reciprocal L c i j :=
    Classical.byContradiction fun no => notFew h s i (fun j e => (no ⟨j,e⟩).elim)
  obtain ⟨j,hj⟩ := first
  apply Classical.byContradiction
  intro no
  exact notFew h s j (fun k hk => Classical.byContradiction fun kj =>
    no ⟨k,j,kj,hk,hj⟩)

end Ternary.Active.Refine
