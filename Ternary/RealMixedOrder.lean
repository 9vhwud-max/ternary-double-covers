import Ternary.RealMixed

/-! Strict separation of the new leading coordinate and the original
five-coordinate strongly connected block. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode

theorem realLine (j : Fin 5) (x : Window 5) :
    allAt j (count B) x % 4 = 2*(field realCover j.succ (none,x) % 2) := by
  have line := Corner.line_mod realDouble (none,x) j.succ
  change (count realCover (none,put x j none) +
    (count realCover (none,put x j (some 0)) + count realCover (none,put x j (some 1)) +
     count realCover (none,put x j (some 2)))) % 4 = _ at line
  rw [realStar,realStar,realStar,realStar] at line
  exact line

private theorem arrow (j k : Fin 5) (x : Window 5) (u : Cut)
    (a : allAt j fast x % 4 = 2) (b : allAt k fast x % 4 = 2)
    (c : allAt k fast (put x j u) % 4 = 0) :
    changes realCover j.succ k.succ := by
  rw [←count_eq,realLine] at a b c
  refine ⟨(none,x),u,by omega,?_⟩
  change field realCover k.succ (none,put x j u) % 2 ≠ _
  omega

private def x : Window 5 := (some 0,some 0,some 0,some 1,some 0,())
private def y : Window 5 := (some 0,some 0,some 0,some 1,some 1,())

private theorem center (j : Fin 5) :
    rank realCover j.succ = rank realCover (4 : Fin 5).succ := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact Nat.le_antisymm
      (ordered _ _ (arrow 0 4 x (some 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (ordered _ _ (arrow 4 0 x (some 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · exact Nat.le_antisymm
      (ordered _ _ (arrow 1 4 x (some 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (ordered _ _ (arrow 4 1 x (some 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · exact Nat.le_antisymm
      (ordered _ _ (arrow 2 4 x (some 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (ordered _ _ (arrow 4 2 x (some 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · exact Nat.le_antisymm
      (ordered _ _ (arrow 3 4 y (some 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (ordered _ _ (arrow 4 3 y (some 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · rfl

theorem realRank (j k : Fin 5) : rank realCover j.succ = rank realCover k.succ :=
  (center j).trans (center k).symm

private theorem newAxis (p : Point 5) :
    (fast (pointWindow p) + 6) % 4 =
      2 * (field realCover 0 (none,pointWindow p) % 2) := by
  have avg := Corner.line_mod realDouble (none,pointWindow p) 0
  have a (v : Fin 3) : count realCover (some v,pointWindow p) = 2 := by
    exact (point_count realCover (v,p)).trans (realDouble (v,p))
  change (count realCover (none,pointWindow p) +
    (count realCover (some 0,pointWindow p) + count realCover (some 1,pointWindow p) +
      count realCover (some 2,pointWindow p))) % 4 = _ at avg
  rw [realStar,count_eq,a,a,a] at avg
  exact avg

private theorem outbound : changes realCover (4 : Fin 5).succ 0 := by
  let p : Point 5 := (0,1,0,1,2,())
  let r : Point 5 := (0,1,0,1,0,())
  have a : allAt 4 fast (pointWindow p) % 4 = 2 := by unfold p; decide +kernel
  rw [←count_eq,realLine] at a
  have b := newAxis p
  have c := newAxis r
  rw [show fast (pointWindow p) = 0 by unfold p; decide +kernel] at b
  rw [show fast (pointWindow r) = 2 by unfold r; decide +kernel] at c
  refine ⟨(none,pointWindow p),some 0,by omega,?_⟩
  change field realCover 0 (none,pointWindow r) % 2 ≠ _
  omega

private theorem isolated {j k : Fin 6} (e : Path realCover j k) : j = 0 → k = 0 := by
  induction e with
  | nil => exact id
  | @step t v _ edge ih =>
    intro hj
    have eq := ih hj
    subst t
    cases v using Fin.cases with
    | zero => rfl
    | succ z =>
      obtain ⟨⟨u,x⟩,w,_,ne⟩ := edge
      exact False.elim (ne (realField z x w u))

theorem realStrict (j : Fin 5) : rank realCover j.succ < rank realCover 0 := by
  rw [center j]
  apply Nat.lt_of_le_of_ne (ordered _ _ outbound)
  intro same
  exact (by decide : (4 : Fin 5).succ ≠ 0) (isolated (same_component same).2 rfl)

end Ternary.Active.Refine.Foot.Mixed
