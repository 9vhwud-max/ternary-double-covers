import Ternary.QuillReserve
import Ternary.QuillWalk
import Ternary.QuillMove
import Ternary.QuillPanel18
import Ternary.QuillPanel12
import Ternary.QuillPanel8
import Ternary.QuillPanel9
import Ternary.QuillPanel7
import Ternary.QuillPanel5
import Ternary.QuillPanel4
import Ternary.QuillPanel3
import Ternary.QuillPanel2
import Ternary.QuillPanel1
import Ternary.QuillPanel0

/-! A five-dimensional minimum always has a four-dimensional minimum section. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


private theorem all_empty {t : P4 × Nat} (p : t ∈ badges) :
    EmptyBand (pack t.1) 0 t.2 := by
  simp only [badges,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclusion0
  · exact exclusion1
  · exact exclusion2
  · exact exclusion3
  · exact exclusion4
  · exact exclusion5
  · exact exclusion6
  · exact exclusion7
  · exact exclusion8
  · exact exclusion9
  · exact exclusion10
  · exact exclusion11
  · exact exclusion12
  · exact exclusion13
  · exact exclusion14
  · exact exclusion15
  · exact exclusion16
  · exact exclusion17
  · exact exclusion18
  · exact exclusion19
  · exact exclusion20
  · exact exclusion21
  · exact exclusion22

private theorem largest (l : List (P4 × Nat)) (h : ∃ t ∈ l, Achieves t.1) :
    ∃ t ∈ l, Achieves t.1 ∧ ∀ u ∈ l, Achieves u.1 → u.2 ≤ t.2 := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    by_cases g : ∃ u ∈ l, Achieves u.1
    · obtain ⟨u,a,b,c⟩ := ih g
      by_cases e : Achieves t.1 ∧ u.2 < t.2
      · refine ⟨t,List.mem_cons_self,e.1,fun s d f => ?_⟩
        rcases List.mem_cons.mp d with rfl|d
        · exact Nat.le_refl _
        exact Nat.le_trans (c s d f) (Nat.le_of_lt e.2)
      · refine ⟨u,List.mem_cons_of_mem _ a,b,fun s d f => ?_⟩
        rcases List.mem_cons.mp d with rfl|d
        · exact Nat.le_of_not_gt (fun z => e ⟨f,z⟩)
        exact c s d f
    · obtain ⟨s,d,f⟩ := h
      rcases List.mem_cons.mp d with rfl|d
      · refine ⟨_,List.mem_cons_self,f,fun u a b => ?_⟩
        rcases List.mem_cons.mp a with rfl|a
        · exact Nat.le_refl _
        exact False.elim (g ⟨u,a,b⟩)
      exact False.elim (g ⟨s,d,f⟩)

theorem impossible {L : List (Box 5)} (p : Broad L) : False := by
  have h : ∃ t ∈ badges, Achieves t.1 := by
    obtain ⟨x,h⟩ := attained p
    obtain ⟨t,a,b,_⟩ := locate h.registered
    exact ⟨t,a,(transport b).mp h⟩
  obtain ⟨t,a,b,c⟩ := largest badges h
  have index {y : P4} (g : Achieves y) : slot y < t.2 ∧ item (slot y) = pack y := by
    obtain ⟨u,v,e,f,r⟩ := locate g.registered
    exact ⟨Nat.lt_of_lt_of_le f (c _ v ((transport e).mp g)),r⟩
  have emp := all_empty a
  obtain ⟨A,u,w,v,z⟩ := b
  have crew (i : Fin 3) : Achieves (table (restrictList A 4 i)) := ⟨A,u,w,i,rfl⟩
  have clash {x y : P4} (r : Row (grid A).1 (grid A).2 t.1 x y)
      (hx : Achieves x) (hy : Achieves y) (ord : slot y ≤ slot x) : False := by
    obtain ⟨f,g⟩ := index hx
    have bad := emp _ (Nat.zero_le _) f (slot y) (Nat.zero_le _) (by omega)
    rw [g,(index hy).2,test_ok u.actual r (u.thin w) u.bill] at bad
    contradiction
  have collision {x y : P4} (r : Row (grid A).1 (grid A).2 t.1 x y)
      (hx : Achieves x) (hy : Achieves y) : False :=
    (Nat.le_total (slot y) (slot x)).elim (clash r hx hy) (clash r.back hy hx)
  have d := u.row 4
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
  · rw [z] at d
    exact collision d (crew 1) (crew 2)
  · rw [z] at d
    exact collision d.flip (crew 0) (crew 2)
  · rw [z] at d
    exact collision d.back.flip (crew 0) (crew 1)

theorem minimum_section {L : List (Box 5)} (h : Double L) (n : L.length = 41) :
    ∃ i v, (restrictList L i v).length = 21 := by
  apply Classical.byContradiction
  intro absent
  refine impossible (L:=L) ⟨h,n,fun i v => ?_⟩
  have e := four_exact.2 _ (restrict_double h i v)
  have : (restrictList L i v).length ≠ 21 := fun p => absent ⟨i,v,p⟩
  omega

theorem concentrated {L : List (Box 5)} (h : Double L) (n : L.length = 41) :
    ∃ i j, i ≠ j ∧ 9 ≤ Xi L j + Xij L i j := by
  obtain ⟨i,v,m⟩ := minimum_section h n
  obtain ⟨p,hp⟩ := axis9 (restrict_double h i v) m
  obtain ⟨j,hij,hj⟩ := pull i p
  have e := Y_cap L i j hij v
  rw [one_eq L v hij hj,hp] at e
  exact ⟨i,j,hij,e⟩

theorem fourteen {L : List (Box 5)} (h : Double L) (n : L.length = 41)
    (a : C L 0 = 0) (b : C L 1 = 3) : 14 ≤ C L 2 := by
  obtain ⟨i,j,hij,t⟩ := concentrated h n
  obtain ⟨s,f,u⟩ := charge h a b
  have := odd_column u hij (by decide)
  have := vol5 h
  omega

end Ternary.Quill
