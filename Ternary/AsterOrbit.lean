import Ternary.AsterProbe

/-! The orbit action transports actual covers in both directions.
This is needed even for the negative part of the classification. -/
namespace Ternary.Aster
open Lower Chart Joint Support Wren Xylem
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def Occurs (x : P4) : Prop :=
  ∃ A : List (Box 4), Double A ∧ A.length = 22 ∧ table A = x

variable {x y : P4}

theorem Occurs.turn0 (h : Occurs x) : Occurs (swap0 x) := by
  obtain ⟨L,h,m,rfl⟩ := h
  obtain ⟨A,u,l,e⟩ := actual0 h
  exact ⟨A,u,l.trans m,e⟩

theorem Occurs.turn1 (h : Occurs x) : Occurs (swap1 x) := by
  obtain ⟨L,h,m,rfl⟩ := h
  obtain ⟨A,u,l,e⟩ := actual1 h
  exact ⟨A,u,l.trans m,e⟩

theorem Occurs.turn2 (h : Occurs x) : Occurs (swap2 x) := by
  obtain ⟨L,h,m,rfl⟩ := h
  obtain ⟨A,u,l,e⟩ := actual2 h
  exact ⟨A,u,l.trans m,e⟩

theorem transport (m : y ∈ orbit x) : Occurs y ↔ Occurs x := by
  simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun h => h,fun h => h⟩
  · exact ⟨fun h => h.turn2,fun h => h.turn2⟩
  · exact ⟨fun h => h.turn1,fun h => h.turn1⟩
  · exact ⟨fun h => h.turn2.turn1,fun h => h.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2,fun h => h.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2,fun h => h.turn2.turn1.turn2⟩
  · exact ⟨fun h => h.turn0,fun h => h.turn0⟩
  · exact ⟨fun h => h.turn2.turn0,fun h => h.turn0.turn2⟩
  · exact ⟨fun h => h.turn1.turn0,fun h => h.turn0.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn0,fun h => h.turn0.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2.turn0,fun h => h.turn0.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2.turn0,fun h => h.turn0.turn2.turn1.turn2⟩
  · exact ⟨fun h => h.turn0.turn1,fun h => h.turn1.turn0⟩
  · exact ⟨fun h => h.turn2.turn0.turn1,fun h => h.turn1.turn0.turn2⟩
  · exact ⟨fun h => h.turn1.turn0.turn1,fun h => h.turn1.turn0.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn0.turn1,fun h => h.turn1.turn0.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2.turn0.turn1,fun h => h.turn1.turn0.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2.turn0.turn1,fun h => h.turn1.turn0.turn2.turn1.turn2⟩
  · exact ⟨fun h => h.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0⟩
  · exact ⟨fun h => h.turn2.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn2⟩
  · exact ⟨fun h => h.turn1.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn2.turn1.turn2⟩

theorem same_rank (m : y ∈ orbit x) : rank y = rank x := by
  have h : (orbit x).map rank = List.replicate 24 (rank x) := by
    have literal : orbit x = [
      x,
      swap2 (x),
      swap1 (x),
      swap2 (swap1 (x)),
      swap1 (swap2 (x)),
      swap2 (swap1 (swap2 (x))),
      swap0 (x),
      swap2 (swap0 (x)),
      swap1 (swap0 (x)),
      swap2 (swap1 (swap0 (x))),
      swap1 (swap2 (swap0 (x))),
      swap2 (swap1 (swap2 (swap0 (x)))),
      swap0 (swap1 (x)),
      swap2 (swap0 (swap1 (x))),
      swap1 (swap0 (swap1 (x))),
      swap2 (swap1 (swap0 (swap1 (x)))),
      swap1 (swap2 (swap0 (swap1 (x)))),
      swap2 (swap1 (swap2 (swap0 (swap1 (x))))),
      swap0 (swap1 (swap2 (x))),
      swap2 (swap0 (swap1 (swap2 (x)))),
      swap1 (swap0 (swap1 (swap2 (x)))),
      swap2 (swap1 (swap0 (swap1 (swap2 (x))))),
      swap1 (swap2 (swap0 (swap1 (swap2 (x))))),
      swap2 (swap1 (swap2 (swap0 (swap1 (swap2 (x))))))] := rfl
    rw [literal]
    simp only [List.map_cons,List.map_nil,rank_swap0,rank_swap1,rank_swap2]
    rfl
  have := List.mem_map_of_mem (f:=rank) m
  rw [h,List.mem_replicate] at this
  exact this.2

def basic (x : P4) :=
  Zinc.filter x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.2.1.1 x.2.1.1.1
    x.1.1.2.2 x.1.2.1.2 x.2.1.1.2 x.1.2.2.1 x.2.1.2.1 x.2.2.1.1

private theorem two (L : List (Box 4)) :
    Joint.Xij L 0 1 = (table L).1.1.2.2 ∧
    Joint.Xij L 0 2 = (table L).1.2.1.2 ∧
    Joint.Xij L 0 3 = (table L).2.1.1.2 ∧
    Joint.Xij L 1 2 = (table L).1.2.2.1 ∧
    Joint.Xij L 1 3 = (table L).2.1.2.1 ∧
    Joint.Xij L 2 3 = (table L).2.2.1.1 := by
  simp only [Joint.Xij, table, Joint.freq, show (0 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ite_false]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply congrArg (total L); funext x; obtain ⟨a,b,c,d,_⟩ := x
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem Occurs.basic_ok (h : Occurs x) (e : x.1.1.1.1 ≤ 2) : basic x = true := by
  obtain ⟨L,cov,_,rfl⟩ := h
  obtain ⟨pq,pr,ps,qr,qs,rs⟩ := two L
  have r0 : Joint.C L 0 = (table L).1.1.1.1 := (Joint.freq_zero L).symm
  have t0 : Joint.Xi L 0 = (table L).1.1.1.2 := (Joint.freq_one L 0).symm
  have t1 : Joint.Xi L 1 = (table L).1.1.2.1 := (Joint.freq_one L 1).symm
  have t2 : Joint.Xi L 2 = (table L).1.2.1.1 := (Joint.freq_one L 2).symm
  have t3 : Joint.Xi L 3 = (table L).2.1.1.1 := (Joint.freq_one L 3).symm
  have f : Joint.Frame 0 1 2 3 := Zinc.frame_intro (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have z := Zinc.allowed cov (by rw [r0]; exact e) f
  simp only [pq,pr,ps,qr,qs,rs,r0,t0,t1,t2,t3] at z
  exact z

theorem Occurs.link (h : Occurs x) : coexist x = true := by
  obtain ⟨_,cov,_,rfl⟩ := h
  exact linked cov

end Ternary.Aster
