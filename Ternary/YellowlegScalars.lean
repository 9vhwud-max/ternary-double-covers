import Ternary.YellowlegColors

/-! Signed scalar identities needed for the cube estimates. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

/-- Signed scalars kept in difference form. In particular no choice of
representatives is needed in the cube recursion. -/
abbrev Bal := Nat × Nat
def addB (a b : Bal) : Bal := (a.1+b.1,a.2+b.2)
def subB (a b : Bal) : Bal := (a.1+b.2,a.2+b.1)
def gap (a : Bal) := a.1-a.2 + (a.2-a.1)
def mag (a : Bal) := gap a * gap a
def diff (a b : Bal) := mag (subB a b)

theorem fold_diff (a b : Bal) : mag (subB a b) = diff a b := rfl

theorem expand_mag (a : Bal) :
    mag a + 2*a.1*a.2 = a.1*a.1 + a.2*a.2 := by
  rcases Nat.le_total a.1 a.2 with h|h
  · have e : gap a + a.1 = a.2 := by unfold gap; omega
    unfold mag; grind
  · have e : gap a + a.2 = a.1 := by unfold gap; omega
    unfold mag; grind

theorem para (a b : Bal) :
    mag (addB a b) + mag (subB a b) = 2*(mag a + mag b) := by
  have t := expand_mag (addB a b)
  have u := expand_mag (subB a b)
  have a' := expand_mag a
  have b' := expand_mag b
  simp only [addB,subB] at *
  grind

theorem para_edge (a b c e : Bal) :
    diff (addB a b) (addB c e) + diff (subB a b) (subB c e) =
      2*(diff a c + diff b e) := by
  have x : subB (addB a b) (addB c e) = addB (subB a c) (subB b e) := by
    simp only [addB,subB,Prod.mk.injEq]; omega
  have y : subB (subB a b) (subB c e) = subB (subB a c) (subB b e) := by
    simp only [subB,Prod.mk.injEq]; omega
  unfold diff
  rw [x,y,para]

theorem distance (a b : Bal) : diff (gap a,0) (gap b,0) ≤ diff a b := by
  have g : gap (subB (gap a,0) (gap b,0)) ≤ gap (subB a b) := by
    simp only [subB,gap]; omega
  exact Nat.mul_le_mul g g

theorem zero_mag (a : Bal) (e : a.1 = a.2) : mag a = 0 := by
  simp [mag,gap,e]

end Ternary.Yellowleg
