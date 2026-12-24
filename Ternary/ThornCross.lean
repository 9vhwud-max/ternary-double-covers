import Ternary.ThornRates

/-! A minimum pivot controls a common three-face on each other cut. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def home : P4 := (shape 0 0 0 0 0 0 0 6,shape 9 0 0 0 0 0 0 6)
def center3 : P3 := shape 6 0 0 0 0 0 0 6
def edge3 : P3 := shape 0 0 0 4 3 0 0 4

variable {A : List (Box 4)} {L : List (Box 5)}

theorem home_eq (h : Double A) (e : A.length=21) (u : Xi A 3=9) : table A = home := by
  have v := optimal_four_support h e
  rw [← table_prof] at v
  have k : (table A).2.1.1.1=9 := (freq_one A 3).trans u
  rcases v with t|t|t|t <;> rw [t] at k
  · contradiction
  · contradiction
  · contradiction
  · exact t

theorem fits_last (A : List (Box 4)) (u) :
    fits (raw3 (restrictList A 3 u)) (add (table A).1 (table A).2)=true := by
  change fits (raw3 (restrictList A 3 u)) (add (part A 3 false) (part A 3 true))=true
  simp only [Xylem.fits,part,add,shape,raw3,Bool.and_eq_true]
  repeat' first | exact decide_eq_true (Joint.cap A 3 _ u) | constructor

theorem center_eq (h : Double A) (e : table A=home) (u) :
    raw3 (restrictList A 3 u) = center3 := by
  have b := fits_last A u
  rw [e] at b
  have v := (Wren.sizes (restrict_double h 3 u)).2
  rw [← raw_view] at v
  generalize raw3 (restrictList A 3 u)=x at *
  simp only [P0,c30,c31,c32,c33,home,Xylem.fits,add,shape,Bool.and_eq_true] at b v
  obtain ⟨⟨⟨⟨⟨⟨⟨b0,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := b
  have := of_decide_eq_true b0
  have := of_decide_eq_true b1
  have := of_decide_eq_true b2
  have := of_decide_eq_true b3
  have := of_decide_eq_true b4
  have := of_decide_eq_true b5
  have := of_decide_eq_true b6
  have := of_decide_eq_true b7
  iterate 3 all_goals apply Prod.ext
  all_goals simp only [center3,shape,P0] <;> omega

theorem edge_eq (h : Double A) (e : table A=home) (k : Fin 4) (t : k.val<3) (u) :
    raw3 (restrictList A k u) = edge3 := by
  have p := axis_row h k
  have g : part A k false = shape 0 0 0 0 9 0 0 0 ∧
      part A k true = shape 0 0 0 6 0 0 0 6 := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · change l400 (table A)=_ ∧ l401 (table A)=_
      rw [e]; exact ⟨rfl,rfl⟩
    · change l410 (table A)=_ ∧ l411 (table A)=_
      rw [e]; exact ⟨rfl,rfl⟩
    · change l420 (table A)=_ ∧ l421 (table A)=_
      rw [e]; exact ⟨rfl,rfl⟩
  rw [g.1,g.2] at p
  have a := p.p.floor; have b := p.q.floor; have c := p.r.floor
  have z := p.size
  change 33 = _ at z
  have f : wt (raw3 (restrictList A k u))=11 ∧
      fits (raw3 (restrictList A k u)) (shape 0 0 0 6 9 0 0 6)=true := by
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl
    · exact ⟨by omega,p.px⟩
    · exact ⟨by omega,p.py⟩
    · exact ⟨by omega,p.pz⟩
  have w := (plane (restrict_double h k u)).opt f.1
  have s := f.2
  simp only [small11,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with w|w|w
  · exact w
  · rw [w] at s; contradiction
  · rw [w] at s; contradiction

/-- Evaluate the same three-dimensional restriction in either order. -/
theorem commuting (L : List (Box 5)) (k : Fin 4) (u v : Fin 3) :
    restrictList (restrictList L k.castSucc u) 3 v =
      restrictList (restrictList L 4 v) k u := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have i : axis (shrink x k.castSucc) 3 = axis x 4 := by
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
    have j : axis (shrink x 4) k = axis x k.castSucc := by
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
    have m : shrink (shrink x k.castSucc) 3 = shrink (shrink x 4) k := by
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
    unfold restrictList at ih ⊢
    by_cases a : (axis x k.castSucc).hit u = 1 <;>
      by_cases b : (axis x 4).hit v = 1 <;> simp [a,b,i,j,m,ih]

/-- The width rule applies only to axes admitting a minimum face. -/
structure Marked (L : List (Box 5)) (v : Fin 3) : Prop where
  cover : Double L
  count : L.length=41
  start : table (restrictList L 4 v)=home
  first : ∀ i, min (Birch.size L 4) 66 ≤ Birch.size L i

variable {v : Fin 3}

theorem Marked.special (h : Marked L v) (u : Fin 3) :
    Jlink (band (table (restrictList L 3 u))) := by
  have s := fits_last (restrictList L (Fin.castSucc (3 : Fin 4)) u) v
  rw [commuting,center_eq (restrict_double h.cover 4 v) h.start] at s
  change fits center3 (add (table (restrictList L 3 u)).1 (table (restrictList L 3 u)).2)=true at s
  simp only [center3,shape,add,Xylem.fits,P0,Bool.and_eq_true] at s
  exact ⟨of_decide_eq_true s.1.1.1.1.1.1.2,of_decide_eq_true s.1.1.1.1.1.1.1⟩

theorem Marked.side (h : Marked L v) (k : Fin 4) (t : k.val<3) (u : Fin 3) :
    Rlink (tri (table (restrictList L k.castSucc u))) := by
  have s := fits_last (restrictList L k.castSucc u) v
  rw [commuting,edge_eq (restrict_double h.cover 4 v) h.start k t] at s
  simp only [edge3,shape,add,Xylem.fits,P0,Bool.and_eq_true] at s
  exact ⟨of_decide_eq_true s.1.1.1.2,of_decide_eq_true s.1.1.2,of_decide_eq_true s.1.1.1.1.1.1.1⟩

end Ternary.Thorn
