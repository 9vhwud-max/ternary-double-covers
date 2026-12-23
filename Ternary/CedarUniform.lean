import Ternary.CedarJoin

/-! If every width is 67, the third layer determines the entire support. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def make8 (t : Edges) (r : Low) : Grid :=
  (((((0,0),(0,0)),
   ((0,0),(4,t.2.2.2.2.2.2.2.2.2))),
   (((0,4),(0,t.2.2.2.2.2.2.2.2.1)),
   ((0,t.2.2.2.2.2.2.1),(t.2.2.2.1,r.2.2.2.2)))),
   ((((3,0),(0,t.2.2.2.2.2.2.2.1)),
   ((0,t.2.2.2.2.2.1),(t.2.2.1,r.2.2.2.1))),
   (((0,t.2.2.2.2.1),(t.2.1,r.2.2.1)),
   ((t.1,r.2.1),(r.1,5)))))

def fourth (x : Grid) : Low := (x.2.2.2.2.1,x.2.2.2.1.2,x.2.2.1.2.2,x.2.1.2.2.2,x.1.2.2.2.2)

theorem rebuild {x : Grid} (k : rim x = seed 5 pairs8) :
    x = make8 (ternary x) (fourth x) := by
  have e := k
  iterate 5 all_goals apply Prod.ext
  all_goals simp only [make8,ternary,fourth]
  all_goals simp only [rim,seed,pairs8,Prod.mk.injEq] at e
  all_goals grind

def targets (t : Edges) : Low :=
  (8-(t.1+t.2.1+t.2.2.1+t.2.2.2.1),
   8-(t.1+t.2.2.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.1),
   8-(t.2.1+t.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1),
   8-(t.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2),
   7-(t.2.2.2.1+t.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2))

def fixed8 (t : Edges) := make8 t (targets t)

theorem uniform_data {t : Edges} {r : Low}
    (h : Actual (make8 t r))
    (w : ∀ i, widthOf (project (make8 t r) i) = 67)
    (l : levels (make8 t r) = (0,3,8,14,11,5)) :
    weight10 t = 14 ∧ limits t = true ∧ r = targets t := by
  obtain ⟨a,b,c,d,e⟩ := r
  have w0 := w 0
  have g0 := (Present_bound (h.face 0)).2
  have w1 := w 1
  have g1 := (Present_bound (h.face 1)).2
  have w2 := w 2
  have g2 := (Present_bound (h.face 2)).2
  have w3 := w 3
  have g3 := (Present_bound (h.face 3)).2
  have w4 := w 4
  have g4 := (Present_bound (h.face 4)).2
  clear h w
  simp only [project,show (0 : Fin 5).val=0 by rfl,
    show (1 : Fin 5).val=1 by rfl,
    show (2 : Fin 5).val=2 by rfl,
    show (3 : Fin 5).val=3 by rfl,
    show (4 : Fin 5).val=4 by rfl,
    widthOf,massRow,add4,add,shape,levels,fare,mass4,c40,c41,c42,c43,c44,P0,
    l400,l410,l420,l430,l401,l411,l421,l431,make8,Prod.mk.injEq] at *
  have mt : weight10 t = 14 := by unfold weight10; omega
  have b0 : t.1+t.2.1+t.2.2.1+t.2.2.2.1 ≤ 7 := by
    clear w0 w1 g1 w2 g2 w3 g3 w4 g4 mt
    omega
  have t0 : a = 8-(t.1+t.2.1+t.2.2.1+t.2.2.2.1) := by
    clear g0 w1 g1 w2 g2 w3 g3 w4 g4 mt b0
    omega
  have b1 : t.1+t.2.2.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.1 ≤ 7 := by
    clear w0 g0 w1 w2 g2 w3 g3 w4 g4 mt b0 t0
    omega
  have t1 : b = 8-(t.1+t.2.2.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.1) := by
    clear w0 g0 g1 w2 g2 w3 g3 w4 g4 mt b0 t0 b1
    omega
  have b2 : t.2.1+t.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1 ≤ 7 := by
    clear w0 g0 w1 g1 w2 w3 g3 w4 g4 mt b0 t0 b1 t1
    omega
  have t2 : c = 8-(t.2.1+t.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1) := by
    clear w0 g0 w1 g1 g2 w3 g3 w4 g4 mt b0 t0 b1 t1 b2
    omega
  have b3 : t.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2 ≤ 7 := by
    clear w0 g0 w1 g1 w2 g2 w3 w4 g4 mt b0 t0 b1 t1 b2 t2
    omega
  have t3 : d = 8-(t.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2) := by
    clear w0 g0 w1 g1 w2 g2 g3 w4 g4 mt b0 t0 b1 t1 b2 t2 b3
    omega
  have b4 : t.2.2.2.1+t.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2 ≤ 6 := by
    clear w0 g0 w1 g1 w2 g2 w3 g3 w4 mt b0 t0 b1 t1 b2 t2 b3 t3
    omega
  have t4 : e = 7-(t.2.2.2.1+t.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2) := by
    clear w0 g0 w1 g1 w2 g2 w3 g3 g4 mt b0 t0 b1 t1 b2 t2 b3 t3 b4
    omega
  refine ⟨mt,?_,?_⟩
  · simp only [limits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨Nat.le_of_eq mt,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩
  · simp only [targets,Prod.mk.injEq]
    exact ⟨t0,t1,t2,t3,t4⟩

theorem fit_uniform {x : Grid} (h : Actual x)
    (k : rim x = seed 5 pairs8)
    (w : ∀ i, widthOf (project x i) = 67)
    (l : levels x = (0,3,8,14,11,5)) :
    weight10 (ternary x) = 14 ∧ limits (ternary x) = true ∧
      x = fixed8 (ternary x) := by
  have r := rebuild k
  rw [r] at h w l
  obtain ⟨a,b,c⟩ := uniform_data h w l
  exact ⟨a,b,r.trans (congrArg _ c)⟩

end Ternary.Cedar
