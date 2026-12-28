import Ternary.FrigatebirdSeventeen

/-! Directional counts with no low ordinary ranks and one point mask. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

def Root (A U : List (Box 4)) :=
  C A 0=0 ∧ C A 1=0 ∧ C U 0=1

def light (A U : List (Box 4)) (i : Fin 4) :=
  2*D A 2 i + 2*D A 3 i + 3*D U 1 i + 4*D U 2 i

def dues (A U : List (Box 4)) :=
  2*C A 2+4*C U 1+5

theorem faces (p : Root A U) (i : Fin 4) (v : Fin 3) :
    C (restrictList A i v) 0=0 ∧
    C (restrictList A i v) 1 ≤ D A 2 i ∧
    C (restrictList U i v) 0 ≤ 1+D U 1 i := by
  have a := Aracari.section_cap A i v 0
  have b := Takahe.bound A i v 1
  have u := point_cap U i v
  simp only [Nat.reduceAdd] at a b
  unfold Root at p
  omega

theorem counts (p : Root A U) (i : Fin 4) :
    sum3 (fun v => C (restrictList A i v) 1) = 2*D A 2 i ∧
    sum3 (fun v => C (restrictList A i v) 2)+D A 2 i=C A 2+2*D A 3 i ∧
    sum3 (fun v => C (restrictList U i v) 0) = 1+2*D U 1 i ∧
    sum3 (fun v => C (restrictList U i v) 1)+D U 1 i=C U 1+2*D U 2 i := by
  have a := fixed A i 1
  have b := fixed A i 2
  have t := fixed_points U i
  have y := fixed U i 1
  have d := degree_le A 1 i
  unfold Root at p
  simp only [Nat.reduceAdd] at a b y
  omega

theorem square_or_line (h : Mixed A U) (p : Root A U) (i : Fin 4) :
    3≤D A 2 i ∨ 1≤D U 1 i := by
  by_cases l : 3≤D A 2 i
  · exact Or.inl l
  have a (v) : 1≤C (restrictList U i v) 0 := by
    have := faces p i v
    have := triangle (letter h i v)
    omega
  have r := (counts p i).2.2.1
  have := a 0
  have := a 1
  have := a 2
  simp only [sum3] at r
  omega

theorem light_sum (A U : List (Box 4)) :
    sumI (light A U)=4*C A 2+6*C A 3+3*C U 1+8*C U 2 := by
  change sumI (fun i => 2*D A 2 i + 2*D A 3 i + 3*D U 1 i + 4*D U 2 i)=_
  simp only [sumI_add,sumI_mul,degree_sum]
  omega

end Ternary.Frigatebird
