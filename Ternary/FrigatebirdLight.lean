import Ternary.FrigatebirdFaces

/-! The seventeen-unit bill in all three letters of one axis. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem leaf (h : Mixed A U) (p : Root A U)
    {i : Fin 4} (k : D U 1 i≤1) (v : Fin 3) :
    17≤bill (restrictList A i v) (restrictList U i v) ∧
    (bill (restrictList A i v) (restrictList U i v)=17 →
      C (restrictList U i v) 0≤1 ∧
      (C (restrictList U i v) 0=1 → 1≤C (restrictList U i v) 1) ∧
      (C (restrictList U i v) 0=1 → C (restrictList U i v) 1≤1 →
        C (restrictList A i v) 1=0 → C (restrictList A i v) 2=4)) := by
  have y := faces p i v
  exact seventeen (letter h i v) y.1 (by omega)

theorem local_price (h : Mixed A U) (p : Root A U)
    {i : Fin 4} (k : D U 1 i≤1) :
    51≤dues A U+2*light A U i ∧
    (dues A U+2*light A U i=51 →
      ∀ v, bill (restrictList A i v) (restrictList U i v)=17) := by
  have u := counts p i
  have z := (leaf h p k 0).1
  have a := (leaf h p k 1).1
  have b := (leaf h p k 2).1
  simp only [sum3] at u
  have r : sum3 (fun v => bill (restrictList A i v) (restrictList U i v)) =
      dues A U+2*light A U i := by
    unfold dues light
    simp only [sum3,bill]
    omega
  simp only [sum3] at r
  constructor
  · omega
  intro e v
  have y : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
  rcases y with rfl|rfl|rfl <;> omega

theorem tight_points (h : Mixed A U) (p : Root A U)
    {i : Fin 4} (k : D U 1 i=1) (e : dues A U+2*light A U i=51) :
    ∀ v, C (restrictList U i v) 0=1 ∧
         1≤C (restrictList U i v) 1 ∧
         (C (restrictList U i v) 1≤1 →
         C (restrictList A i v) 1=0 → C (restrictList A i v) 2=4) := by
  have le : D U 1 i≤1 := Nat.le_of_eq k
  have f (v) := (leaf h p le v).2 ((local_price h p le).2 e v)
  intro v
  have z := (counts p i).2.2.1
  simp only [sum3] at z
  have y : C (restrictList U i v) 0=1 := by
    have := (f 0).1
    have := (f 1).1
    have := (f 2).1
    have r : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
    rcases r with rfl|rfl|rfl <;> omega
  exact ⟨y,(f v).2.1 y,(f v).2.2 y⟩

end Ternary.Frigatebird
