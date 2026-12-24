import Ternary.ThornLow

/-! One full pair-support table, up to a permutation. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


/-- The nonzero support counts outside the residual cube. -/
def arm := shape 0 0 0 0 0 0 0 6
def topCell := shape 12 0 0 0 0 0 0 6
def form (x : P3) : Grid := ((x,arm),(arm,topCell))

variable {L : List (Box 5)} {v : Fin 3}

theorem Marked.tip (h : Marked L v) :
    (grid L).1.1=tip0 ∨ (grid L).1.1=tip1 ∨ (grid L).1.1=tip2 := by
  have h0 := (minimum_ranks h.cover h.count).1
  have r := h.shared
  rw [h.collapse] at r
  obtain ⟨u,v,w⟩ := lights r
  have b := h.collapse
  have e := singles_eq L
  have d := surface_eq L
  simp only [P0,singles5,surface,low,edge,Prod.mk.injEq] at e d
  simp only [P0,matrix,gather,pack3,c30,c31,c32,c33,wished,Mat.mk.injEq,Col.mk.injEq] at b
  have x := row0 h.cover h0 (by omega) (by omega) (by omega) (by omega)
  have y := row1 h.cover h0 (by omega) (by omega) (by omega) (by omega)
  have p := Xi_no_one h.cover h0 0
  have q := Xi_no_one h.cover h0 1
  have z := Xi_no_one h.cover h0 2
  simp only [Light,stamp0,stamp1,stamp2] at u v w
  obtain ⟨a0,a1,a2,_,_⟩ := e
  obtain ⟨b0,b1,_,_,b2,_⟩ := d
  rw [← a0,← a1,← a2,← b0,← b1] at x
  rw [← a0,← a1,← a2,← b0,← b2] at y
  have t := star_match (by omega) (by omega) (by omega) (by omega) (by omega) u v w x y
  rcases t with t|t|t
  · left; iterate 3 all_goals apply Prod.ext
    all_goals simp only [tip0,shape,P0] <;> omega
  · right; left; iterate 3 all_goals apply Prod.ext
    all_goals simp only [tip1,shape,P0] <;> omega
  · right; right; iterate 3 all_goals apply Prod.ext
    all_goals simp only [tip2,shape,P0] <;> omega

theorem arm_eq {x : P3} {k : Nat} (h : pack3 x=⟨k,0,0,6⟩) :
    x=shape k 0 0 0 0 0 0 6 := by
  simp only [P0,pack3,c30,c31,c32,c33,Col.mk.injEq] at h
  iterate 3 all_goals apply Prod.ext
  all_goals simp only [shape,P0] <;> omega

theorem Marked.form_eq (h : Marked L v) :
    grid L=form tip0 ∨ grid L=form tip1 ∨ grid L=form tip2 := by
  have b := h.collapse
  simp only [matrix,gather,wished,Mat.mk.injEq] at b
  have s : grid L=form (grid L).1.1 :=
    Prod.ext (Prod.ext rfl (arm_eq b.2.1)) (Prod.ext (arm_eq b.2.2.1) (arm_eq b.2.2.2))
  rcases h.tip with t|t|t
  · exact Or.inl (s.trans (congrArg form t))
  · exact Or.inr (Or.inl (s.trans (congrArg form t)))
  · exact Or.inr (Or.inr (s.trans (congrArg form t)))

/-- Every minimum has exactly seven nonempty pair-support classes.  The
displayed alternatives differ only by a permutation of the first three axes. -/
theorem minimum_support (h : Double L) (m : L.length=41) :
    ∃ s i j k l v, Five s i j k l ∧ Marked (L.map (arrange s i j k l)) v ∧
      (grid (L.map (arrange s i j k l))=form tip0 ∨
       grid (L.map (arrange s i j k l))=form tip1 ∨
       grid (L.map (arrange s i j k l))=form tip2) := by
  obtain ⟨s,i,j,k,l,v,f,t⟩ := mark h m
  exact ⟨s,i,j,k,l,v,f,t,t.form_eq⟩

end Ternary.Thorn
