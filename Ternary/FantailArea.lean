import Ternary.RufousRemaining

/-! Total area of the joint visibility matrix at two coordinates. -/
namespace Ternary.Fantail
open Lower Chart
set_option maxHeartbeats 2770000
set_option maxRecDepth 4096

open Greylag Rosella Rufous
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
noncomputable def cell (B : Pool I) (i j : I) (u v : Cut) :=
  scan (Branch B i u) j v

noncomputable def row (B : Pool I) (i j : I) (u : Cut) := span (Branch B i u) j
noncomputable def area (B : Pool I) (i j : I) := Greylag.four (row B i j)

theorem exchange (F : Cut → Cut → Nat) :
    Greylag.four (fun u => Greylag.four (F u)) =
      Greylag.four (fun v => Greylag.four (fun u => F u v)) := by
  simp only [Greylag.four];omega

theorem reflect (B : Pool I) (i j : I) (u v : Cut) : cell B i j u v=cell B j i v u := by
  unfold cell scan
  rw [Rosella.commute]

theorem transpose (B : Pool I) (i j : I) : area B i j=area B j i := by
  unfold area row span
  change Greylag.four (fun u => Greylag.four (cell B i j u))=_
  rw [exchange (cell B i j)]
  simp only [reflect B i j]
  rfl

theorem full (h : Three B i) (g : Pin B i) (u : Cut) : Live (Branch B i u) := by
  cases u with
  | none => exact present g
  | some _ => exact tri_marks h _

theorem row_cost (h : Three B i) (g : Pin B i) (j : I) (u : Cut) :
    2+flag B i j u ≤ row B i j u := by
  unfold row flag
  by_cases y : Varies (Branch B i u) j
  · rw [yes y];exact Rosella.spread y
  rw [no y];exact two (full h g u) j

theorem sum_cost (h : Three B i) (s : Three B j) :
    10≤Greylag.four (fun u => 2+flag B i j u) := by
  rw [four_add]
  change 10≤8+diffsum B i j
  have := tri_diffs h s;omega

theorem at_least_ten (h : Three B i) (g : Pin B i) (s : Three B j) :
    10≤area B i j := Nat.le_trans (sum_cost h s) (four_mono (row_cost h g j))

theorem at_most_three (h : Three B i) (g : Pin B i) (s : Three B j)
    (d : area B i j≤10) (u : Cut) : row B i j u≤3 := by
  apply Classical.byContradiction;intro m
  have z : flag B i j u≤1 := le_one _
  have w := extra _ _ (row_cost h g j) (u:=u) (by omega)
  have := sum_cost h s
  unfold area at d;omega

end Ternary.Fantail
