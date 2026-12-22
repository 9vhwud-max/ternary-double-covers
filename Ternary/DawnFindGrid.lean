import Ternary.DawnFind

/-! Planar support estimates. No assumption on the intersection graph. -/
namespace Ternary.DawnFind
open Lower CometCore
set_option maxHeartbeats 2000000

def plane : Window 2 := (none,none,())
def row (i : Fin 3) : Window 2 := (some i, none, ())
def col (i : Fin 3) : Window 2 := (none,some i,())
def wt (D : Point 2 → Nat) := census 1 1 (d:=2) (fun x => mass x D % 2)
def Good (D : Point 2 → Nat) :=
  (mass plane D ≤ 8 → wt D ≤ 12) ∧
  (mass plane D ≤ 4 → wt D ≤ 8 ∨ (mass plane D = 3 ∧
    ∀ i, mass (row i) D = 1 ∧ mass (col i) D = 1))

private def grid (a b c d e f g h i : Fin 2) : Point 2 → Nat :=
  fun t => match t.1, t.2.1 with
    | 0,0 => a.val
    | 0,1 => b.val
    | 0,2 => c.val
    | 1,0 => d.val
    | 1,1 => e.val
    | 1,2 => f.val
    | 2,0 => g.val
    | 2,1 => h.val
    | 2,2 => i.val

private theorem grids : ∀ a b c d e f g h i, Good (grid a b c d e f g h i) := by
  unfold Good;decide +kernel

theorem good (D : Point 2 → Nat) (h : ∀ t, D t ≤ 1) : Good D := by
  let q (i j : Fin 3) : Fin 2 := ⟨D (i,j,()),Nat.lt_succ_of_le (h _)⟩
  have e : D = grid (q 0 0) (q 0 1) (q 0 2) (q 1 0) (q 1 1) (q 1 2) (q 2 0)
      (q 2 1) (q 2 2) := by
    funext t; obtain ⟨i,j,a⟩ := t
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl
  rw [e];apply grids

end Ternary.DawnFind
