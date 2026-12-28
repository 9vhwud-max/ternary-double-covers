import Ternary.TakaheDetached

/-! Descent from eight ordinary cubes on four axes to four squares on three axes. -/
namespace Ternary.Takahe
open Lower Chart
set_option maxHeartbeats 2540000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

def Base (A U : List (Box 4)) :=
  C A 0=0 ∧ C A 1=0 ∧ C A 2=0 ∧ C U 0=1 ∧ C U 1=4

def Critical (A U : List (Box 4)) (i : Fin 4) :=
  Base A U ∧ D A 3 i=6 ∧ D U 2 i=0

theorem section0 (h : Mixed A U) (z : Base A U) (i : Fin 4) (v : Fin 3) :
    C (restrictList A i v) 0=0 ∧ C (restrictList A i v) 1=0 ∧
    C (restrictList U i v) 0=1 := by
  obtain ⟨a,b,c,u,w⟩ := z
  have f := Aracari.section_cap A i v 0
  have g := Aracari.section_cap A i v 1
  simp only [Nat.reduceAdd] at f g
  have l := Aracari.attain h (fun B => 3*C B 0+2*C B 1)
    (fun B => 6*C B 0) 6 (fun _ _ h' => triangle h') (by
      simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
      omega) i v
  omega

theorem axis_line (h : Mixed A U) (z : Base A U) (i : Fin 4) :
    D U 1 i=1 := by
  have m (v) := (section0 h z i v).2.2
  have f := fixed_points U i
  simp only [sum3,m] at f
  unfold Base at z
  omega

theorem scale (h : Mixed A U) (z : Base A U) (i : Fin 4) (v : Fin 3) :
    6≤C (restrictList A i v) 2 + 2*C (restrictList U i v) 1 := by
  have := section0 h z i v
  have := Woodhen.price3 (letter h i v)
  omega

theorem payment (h : Mixed A U) (z : Base A U) (i : Fin 4) :
    6≤D A 3 i+2*D U 2 i ∧
    (D A 3 i+2*D U 2 i=6 → ∀ v, C (restrictList A i v) 2 + 2*C (restrictList U i v) 1=6) := by
  have k := axis_line h z i
  have p := fixed U i 1
  have q := fixed A i 2
  have c := degree_le A 2 i
  have := scale h z i 0
  have := scale h z i 1
  have := scale h z i 2
  unfold Base at z
  simp only [sum3,Nat.reduceAdd] at p q
  constructor
  · omega
  intro f v
  have u : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
  rcases u with rfl|rfl|rfl <;> omega

theorem section_price (h : Mixed A U) {i : Fin 4} (z : Critical A U i) (v : Fin 3) :
    C (restrictList A i v) 2 + 2*C (restrictList U i v) 1=6 ∧
    1 ≤ C (restrictList U i v) 1 := by
  obtain ⟨w,c,d⟩ := z
  have := (payment h w i).2 (by omega) v
  have := section0 h w i v
  have := mass3 (letter h i v)
  omega

theorem section1 (h : Mixed A U) {i : Fin 4} (z : Critical A U i) (v : Fin 3) :
    C (restrictList A i v) 2=4 ∧ C (restrictList U i v) 1=1 := by
  have d := axis_line h z.1 i
  have f := fixed U i 1
  simp only [sum3,Nat.reduceAdd] at f
  have := (section_price h z 0).2
  have := (section_price h z 1).2
  have := (section_price h z 2).2
  have e : C U 1=4 := z.1.2.2.2.2
  have w := z.2.2
  have x : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
  have := (section_price h z v).1
  rcases x with rfl|rfl|rfl <;> omega

end Ternary.Takahe
