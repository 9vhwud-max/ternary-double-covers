import Ternary.QuillMass
import Ternary.LarchClose

/-! Combining the two prices bounds all five widths at once. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {L : List (Box 5)}

def marks (L : List (Box 5)) :=
  C L 1 + 2*C L 2 + 3*C L 3 + 4*C L 4 + 5*C L 5

theorem mark_cap (h : Double L) (n : L.length = 41) : marks L ≤ 128 := by
  have a := Larch.first_five h
  have b := Yarrow.lift_three h
  have c := size5 L
  have d := vol5 h
  unfold marks
  omega

theorem span_cap (h : Double L) (n : L.length = 41) :
    sumI (Birch.size L) ≤ 333 := by
  have := mark_cap h n
  unfold marks at this
  rw [Birch.total_size]
  have := size5 L
  omega

structure Broad (L : List (Box 5)) : Prop where
  cover : Double L
  count : L.length = 41
  wide : ∀ i v, 22 ≤ (restrictList L i v).length

theorem Broad.row {L : List (Box 5)} (p : Broad L) (i : Fin 5) :
    Row (part5 L i false) (part5 L i true) (table (restrictList L i 0))
      (table (restrictList L i 1)) (table (restrictList L i 2)) := by
  have d (v) := screen (restrict_double p.cover i v)
    (p.wide i v)
  have u (m : Word Bool 4) := Joint.together L i m
  simp only [sum3,Nat.two_mul] at u
  have g (v : Fin 3) :
      fits4 (table (restrictList L i v)) (add4 (part5 L i false) (part5 L i true)) = true := by
    simp only [fits4,Xylem.fits,part5,add4,add,shape,table,Bool.and_eq_true]
    repeat' first | exact decide_eq_true (Joint.cap L i _ v) | constructor
  refine ⟨d 0,d 1,d 2,?_,g _,g _,g _⟩
  simp only [massRow,part5,add4,add,shape,table,Prod.mk.injEq]
  exact ⟨⟨⟨⟨u _,u _⟩,⟨u _,u _⟩⟩,⟨⟨u _,u _⟩,⟨u _,u _⟩⟩⟩,⟨⟨⟨u _,u _⟩,⟨u _,u _⟩⟩,⟨⟨u _,u _⟩,⟨u _,u _⟩⟩⟩⟩

theorem Broad.actual (p : Broad L) : Actual (grid L) := by
  constructor
  · intro i; rw [project_grid]; exact ⟨_,_,_,p.row i⟩
  · have r := rank_grid L (fun _ => 1)
    simp only [total_const,Nat.one_mul,Nat.mul_one,p.count] at r
    unfold mass4
    omega

theorem Broad.bill (p : Broad L) : 1374 ≤ Quill.bill (grid L) := by
  have t := levels_eq L
  simp only [levels,Prod.mk.injEq,P0] at t
  have := Larch.first_five p.cover
  rw [p.count] at this
  simp only [Quill.bill,P0]
  omega

theorem Broad.force (p : Broad L) (i : Fin 5) :
    66 ≤ Birch.size L i ∧
    (Birch.size L i = 66 → ∀ v, (restrictList L i v).length = 22) := by
  have := p.wide i 0
  have := p.wide i 1
  have := p.wide i 2
  simp only [Birch.size,sum3]
  refine ⟨by omega,?_⟩
  intro e v
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem Broad.pivot (p : Broad L) : ∃ i, Birch.size L i = 66 := by
  apply Classical.byContradiction
  intro w
  have big (i) : 67 ≤ Birch.size L i := by
    have := (p.force i).1
    have : Birch.size L i ≠ 66 := fun e => w ⟨i,e⟩
    omega
  have u := span_cap p.cover p.count
  have lo : 335 ≤ sumI (Birch.size L) := sumI_mono (fun i => big i)
  omega

private theorem missing (w : Grid) (p : Actual w) :
    omit0 (add4 w.1 w.2) ≤ 16 ∧ omit1 (add4 w.1 w.2) ≤ 16 ∧
    omit2 (add4 w.1 w.2) ≤ 16 ∧ omit3 (add4 w.1 w.2) ≤ 16 := by
  have e := p.size
  have r := tight p 0
  have s := tight p 1
  have t := tight p 2
  have u := tight p 3
  change 66 ≤ widthOf ((l400 w.1,l400 w.2),(l401 w.1,l401 w.2)) at r
  change 66 ≤ widthOf ((l410 w.1,l410 w.2),(l411 w.1,l411 w.2)) at s
  change 66 ≤ widthOf ((l420 w.1,l420 w.2),(l421 w.1,l421 w.2)) at t
  change 66 ≤ widthOf ((l430 w.1,l430 w.2),(l431 w.1,l431 w.2)) at u
  simp only [widthOf,massRow,plus_size] at r s t u
  simp only [l400,l401,l410,l411,l420,l421,l430,l431,omit0,omit1,omit2,omit3,
    mass4,c40,c41,c42,c43,c44,add4,add,shape,P0] at e r s t u ⊢
  omega

theorem Broad.thin (p : Broad L) (e : Birch.size L 4 = 66) :
    Thin (add4 (grid L).1 (grid L).2) := by
  obtain ⟨a,b,c,d⟩ := missing _ p.actual
  have t := p.actual.size
  refine ⟨by rw [plus_size,t]; omega,a,b,c,d,?_⟩
  have g : widthOf (grid L) = 66 := by
    rw [widthOf,grid,(p.row 4).total,plus_size,plus_size,mass_table,mass_table,mass_table]
    exact e
  rw [widthOf,massRow,plus_size,plus_size] at g
  have r := levels_eq L
  have f := mark_cap p.cover p.count
  rw [height_add]
  simp only [levels,Prod.mk.injEq,marks,mass4,height,P0] at f t g r ⊢
  omega

end Ternary.Quill
