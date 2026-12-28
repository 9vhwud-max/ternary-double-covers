import Ternary.RollerWheel

/-! No three templates suffice for these groups; a first star generates the warm triangle. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem unique_pattern {b : Box j} {e : Sheet j} (g : Plain e)
    (h : Matches e b) : e=own b := by
  induction j with
  | zero => exact @Subsingleton.elim Unit _ _ _
  | succ j ih =>
    refine Prod.ext ?_ (ih g.2 h.2)
    have z := h.1
    rcases g.1 with t|⟨v,t⟩
    · have hz : isPair b.1=1 := by simpa [t] using z
      simp [own,hz,t]
    have hz : b.1=.one v := by simpa [t] using z
    simp [own,hz,t,isPair]

theorem forced {C : List (Sheet 4)} (h : Tags C arcs) : heads4 ⊆ C.map relax := by
  intro f hf
  simp only [heads4,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · obtain ⟨e,he,m⟩ := h arc0 (by simp [arcs]) (by simp [arc0])
    exact List.mem_map.mpr ⟨e,he,unique_pattern (plain_relax e)
      (relaxed (m _ List.mem_cons_self))⟩
  · obtain ⟨e,he,m⟩ := h arc1 (by simp [arcs]) (by simp [arc1])
    exact List.mem_map.mpr ⟨e,he,unique_pattern (plain_relax e)
      (relaxed (m _ List.mem_cons_self))⟩
  · obtain ⟨e,he,m⟩ := h arc2 (by simp [arcs]) (by simp [arc2])
    exact List.mem_map.mpr ⟨e,he,unique_pattern (plain_relax e)
      (relaxed (m _ List.mem_cons_self))⟩
  · obtain ⟨e,he,m⟩ := h arc3 (by simp [arcs]) (by simp [arc3])
    exact List.mem_map.mpr ⟨e,he,unique_pattern (plain_relax e)
      (relaxed (m _ List.mem_cons_self))⟩

theorem requires_four {C : List (Sheet 4)} (h : Tags C arcs) : 4≤C.length := by
  letI : DecidableEq (Sheet 4) := by change DecidableEq (Option Side × Option Side × Option Side × Option Side × Unit);infer_instance
  have hd : heads4.Nodup := by decide
  have := hd.length_le_of_subset (forced h)
  rwa [List.length_map] at this

theorem residual_rgb : newly heads4=RGB ∧ openCount RGB=2 ∧
    ¬Agree false (pattern true true false true) false (pattern true true true false) := by
  refine ⟨rfl,rfl,?_⟩
  rw [←test_iff]
  decide +kernel

end Ternary.Roller
