import Ternary.Obstruct
import Ternary.WallExample

/-! A nonempty single-odd hole but no nonzero tile obtainable by
clean or pair-controlled five-cuts, even allowing three controls. -/
namespace Ternary.Active.Refine.Cascade.Obstruct
open Chart Lower Foot.Mixed Relax Wall
open scoped Classical

private def origin : Point 5 := (0,0,0,0,0,())
private theorem blank : blankPt origin := by unfold blankPt; decide
private theorem binary : inside (pointWindow origin) := by unfold inside; decide

theorem wall_hole :
    count cover (none,pointWindow origin) = 0 ∧
    field cover 0 (none,pointWindow origin) % 2 = 1 ∧
    ¬Two cover (none,pointWindow origin) := by
  refine ⟨?_,(exterior none _).mpr binary,?_⟩
  · rw [cover,completion_star,point_count,core_tally,ite_eq_left blank]
  have unique (i : Fin 6) (h : field cover i (none,pointWindow origin) % 2 = 1) :
      i = 0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [internal,quiet _ blank] at h
      contradiction
  rintro ⟨i,j,a,b,ne⟩
  exact ne ((unique i a).trans (unique j b).symm)

private theorem spare : ∀ k i j t : Fin 6, ∃ r : Fin 5,
    r.succ ≠ k ∧ r.succ ≠ i ∧ r.succ ≠ j ∧ r.succ ≠ t := by
  decide +kernel

theorem wall_dense : Dense cover := by
  intro k i j t
  obtain ⟨r,rk,b,c,e⟩ := spare k i j t
  refine ⟨r.succ,rk,b,c,e,?_⟩
  cases k using Fin.cases with
  | zero =>
    refine ⟨(none,pointWindow origin),none,?_⟩
    intro same
    have v : inside (put (pointWindow origin) r none) :=
      (exterior none _).mp (same.trans ((exterior none _).mpr binary))
    have w := v r
    rw [axis_put_self] at w
    simp at w
  | succ h =>
    obtain ⟨x,u,_,f⟩ := arrows r h (fun p => rk (congrArg Fin.succ p))
    exact ⟨x,u,f⟩

theorem separation :
    Double cover ∧ Five cover ∧ cover.length = 910 ∧
    ExistsPacking cover ∧ ¬FromCuts cover := by
  have h := obstruction
  have w := h.2.2.1
  refine ⟨h.1,w,h.2.1,(abstract_iff h.1 w).mpr ?_,
    no_packing wall_dense ⟨_,wall_hole.1,wall_hole.2.2⟩⟩
  rw [size_cover]
  decide

end Ternary.Active.Refine.Cascade.Obstruct
