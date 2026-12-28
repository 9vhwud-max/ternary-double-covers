import Ternary.WoodhenBridge

/-! Counting tight axes using actual ordinary squares. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

def cost (L M : List (Box d)) :=
  3*C L 0+2*C L 1+6*C M 0

theorem cuts (h : Mixed A U) (i : Fin (d+1)) :
    18 ≤ cost A U + 4*D A 1 i + 4*D A 2 i + 12*D U 1 i ∧
    (cost A U + 4*D A 1 i + 4*D A 2 i + 12*D U 1 i = 18 →
      ∀ v, Rigid (restrictList A i v)) := by
  have s := fixed_points A i
  have t := fixed_points U i
  have r := fixed A i 1
  have a := triangle (letter h i 0)
  have b := triangle (letter h i 1)
  have c := triangle (letter h i 2)
  simp only [sum3,Nat.reduceAdd] at s t r
  unfold cost
  constructor
  · omega
  intro eq v
  have rigid {X Y : List (Box d)} (q : 3*C X 0+2*C X 1+6*C Y 0=6) : Rigid X := by
    unfold Rigid
    omega
  have x : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
  rcases x with rfl|rfl|rfl
  · apply rigid (Y:=restrictList U i 0); omega
  · apply rigid (Y:=restrictList U i 1); omega
  · apply rigid (Y:=restrictList U i 2); omega

variable {S M : List (Box (d+1+1))}

/-- At the minimum point-line price, axis tightness cannot be
achieved in isolation on every coordinate. -/
theorem sparse (h : Mixed S M) (z : cost S M=6) :
    12*(d+1+1) ≤ 4*C S 1 + 7*C S 2 + 12*C M 1 := by
  let g := fun i => if D S 1 i=0 ∧ D S 2 i=3 ∧ D M 1 i=0 then 1 else 0
  have hg (i) : 0<g i → Tight S i := by
    simp only [g]
    split
    · rename_i y
      exact fun _ => ⟨y.1,y.2.1,(cuts h i).2 (by omega)⟩
    · omega
  have y := thin h g (by intro i; unfold g; split <;> omega) hg
  have w : sumI (fun _ : Fin (d+1+1) => 12*1) ≤
      sumI (fun i => 4*D S 1 i + 3*D S 2 i + 12*D M 1 i + 3*g i) := by
    apply sumI_mono
    intro i
    have l := (cuts h i).1
    have b : D S 1 i=0 ∨ D S 1 i=3 := by
      have := degree_le S 1 i
      by_cases q : D S 1 i=0
      · exact Or.inl q
      · have m := congruence h
        unfold cost at z
        exact Or.inr (triple h (by omega) (by omega) i (by omega))
    unfold g
    split <;> omega
  simp only [sumI_add,sumI_mul,degree_sum,Myrtle.sumOne] at w
  omega

end Ternary.Woodhen
