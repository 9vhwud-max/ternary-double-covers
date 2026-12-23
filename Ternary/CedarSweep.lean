import Ternary.CedarQuery

/-! Independent tests applied to the same reconstructed support table. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def fare (v : P4) : Nat := 7*c40 v + 6*c41 v + 4*c42 v

theorem fare_add (x y : P4) : fare (add4 x y) = fare x + fare y := by
  simp only [P0,fare,c40,c41,c42,add4,add,shape]
  omega

theorem Present_bound {a b : P4} (h : Present a b) :
    66 ≤ mass4 (massRow a b) ∧ 138 ≤ fare (massRow a b) := by
  obtain ⟨x,y,z,p⟩ := h
  have := p.p.floor
  have := p.q.floor
  have := p.r.floor
  have : 46 ≤ fare x := p.p.fare
  have : 46 ≤ fare y := p.q.fare
  have : 46 ≤ fare z := p.r.fare
  rw [p.total,plus_size,plus_size,fare_add,fare_add]
  omega

def cheap (a : Grid) :=
  let v := massRow a.1 a.2
  decide (66 ≤ mass4 v) && decide (138 ≤ fare v)

def fast (a : Grid) :=
  let v := massRow a.1 a.2
  decide (68 ≤ mass4 v) || quick v (add4 a.1 a.2) (mass4 v == 66)

def four (f : Grid → Bool) (u : Grid) :=
  f (project u 0) && f (project u 1) && f (project u 2) && f (project u 3)

def survey (hard : Bool) (x : Grid) :=
  four cheap x && four fast x && (!hard || four possible x)

theorem tight {x : Grid} (h : Actual x) (i : Fin 5) :
    66 ≤ widthOf (project x i) := (Present_bound (h.face i)).1

theorem survey_ok {x : Grid} (h : Actual x) (hard : Bool) :
    survey hard x = true := by
  have both (i : Fin 5) : cheap (project x i) = true := by
    have e := Present_bound (h.face i)
    simp only [cheap,decide_eq_true e.1,decide_eq_true e.2,Bool.true_and]
  have pos (i : Fin 5) : fast (project x i) = true := by
    simp only [fast,Bool.or_eq_true,decide_eq_true_eq]
    by_cases t : 68 ≤ mass4 (massRow (project x i).1 (project x i).2)
    · exact .inl t
    · exact .inr (quick_ok (h.face i) (by omega))
  have fine (i : Fin 5) : possible (project x i) = true := possible_ok (h.face i)
  simp only [survey,four,both,pos,fine,Bool.true_and,Bool.or_true]

end Ternary.Cedar
