import Ternary.EmberRepair

/-! The half-multiplicity of each of the nine projected lists,
including imbalanced omission counts. -/
namespace Ternary.Ember
open Lower Chart Cycle DawnMix EmberAxis
set_option maxHeartbeats 2000000
variable {d : Nat} {A S M : List (Box (d+3))}

def active (A : List (Box (d+3))) (x : Point d) :=
  total A fun b => hit (tail b) x
def loss (A : List (Box (d+3))) (x : Point d) := 6-active A x
def half (A : List (Box (d+3))) (x : Point d) (i j : Letter) :=
  3 + row A i x + col A j x - active A x
def cross (A : List (Box (d+3))) (x : Point d) (i j : Letter) :=
  tally (bins A line i j) x / 2
def ordinary (S : List (Box (d+3))) (x : Point d) (i j : Letter) :=
  tally (bins S line i j) x
def zeros (A : List (Box (d+3))) (x : Point d) :=
  grid fun i j => gap (half A x i j)
def burden (S : List (Box (d+3))) (x : Point d) :=
  grid fun i j => extraOrd (ordinary S x i j)

theorem cell (h : Mixed (A++S) M) (p : Pairs A) (x : Point d) (i j : Letter) :
    half A x i j + active A x = 3 + row A i x + col A j x ∧
    cross A x i j + row A i x + col A j x =
        active A x + tally (bins A tag i j) x ∧
    2*cross A x i j + ordinary S x i j + 2*tally (bins M line i j) x = 6 ∧
    ordinary S x i j + 2*tally (bins A tag i j ++ bins M line i j) x = 2*half A x i j := by
  have a := accounting p x i j
  have u := lineSix h i j x
  unfold half active cross ordinary
  rw [count_join]
  omega

theorem margins (h : Mixed (A++S) M) (p : Pairs A) (x : Point d) :
    (∀ i, tri (cross A x i) + 2*row A i x = 2*active A x) ∧
    (∀ i, active A x ≤ row A i x + 4) ∧
    (∀ j, active A x ≤ col A j x + 4) ∧ active A x ≤ 6 := by
  obtain ⟨r,c,v,w⟩ := totals p x
  change _ = active A x at r c
  have y (i j) := (cell h p x i j).2
  have f (i) : tri (cross A x i) + 2*row A i x = 2*active A x := by
    have a := v i
    have := y i 0;have := y i 1;have := y i 2
    simp only [tri] at a c ⊢
    omega
  have l (i) : active A x ≤ row A i x + 4 := by
    have := f i
    have := y i 0;have := y i 1;have := y i 2
    simp only [tri] at *;omega
  refine ⟨f,l,fun j => ?_,?_⟩
  · have a := w j
    have := y 0 j;have := y 1 j;have := y 2 j
    simp only [tri] at a r;omega
  · have := l 0;have := l 1;have := l 2
    simp only [tri] at r;omega

theorem sumHalf (h : Mixed (A++S) M) (p : Pairs A) (x : Point d) :
    grid (half A x) = 9+3*loss A x := by
  obtain ⟨r,c,_,_⟩ := totals p x
  change _ = active A x at r c
  have e (i) : tri (half A x i) + 2*active A x = 9+3*row A i x := by
    have := (cell h p x i 0).1;have := (cell h p x i 1).1;have := (cell h p x i 2).1
    simp only [tri] at c ⊢;omega
  have := e 0;have := e 1;have := e 2
  have := (margins h p x).2.2.2
  unfold loss
  simp only [grid,tri] at *
  omega

theorem totalCuts (h : Mixed (A++S) M) (p : Pairs A) (x : Point d) :
    grid (fun i j => cuts (half A x i j) (ordinary S x i j)) =
    3*loss A x + zeros A x + burden S x := by
  have e (i j) : cuts (half A x i j) (ordinary S x i j) + 1 =
      half A x i j + gap (half A x i j) + extraOrd (ordinary S x i j) := by
    unfold gap cuts;omega
  have f (i) : tri (fun j => cuts (half A x i j) (ordinary S x i j)) + 3 =
      tri (half A x i) + tri (fun j => gap (half A x i j)) +
        tri (fun j => extraOrd (ordinary S x i j)) := by
    have := e i 0;have := e i 1;have := e i 2
    simp only [tri];omega
  have := f 0;have := f 1;have := f 2;have := sumHalf h p x
  simp only [zeros,burden,grid,tri] at *
  omega

end Ternary.Ember
