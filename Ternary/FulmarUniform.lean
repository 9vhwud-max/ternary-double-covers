import Ternary.FulmarSelect

/-! Common pair positions with arbitrary singleton letters. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

open scoped Classical
variable {B : List (Box (d+j))}

theorem reassemble (hu : Uniform j d B) {b : Box (d+j)} (hb : b∈B)
    {t : Point d} (he : hit (separate d j b).2 t=1)
    (A : List (Block j d))
    (ha : tally (stack A) = tally (away j t B)) :
    tally (stack ((bin j t B,(separate d j b).2)::A)) = tally B := by
  funext z
  obtain ⟨x,y,rfl⟩ := unmerge j d z
  change tally (Lift.tensor (bin j t B) [(separate d j b).2] ++ stack A) _ = _
  rw [Cycle.count_join,Lift.count_tensor,ha,split_merge,away_tally hu]
  have e1 : tally [(separate d j b).2] y = hit (separate d j b).2 y := by simp [tally]
  rw [e1,point_hit hu hb he y,bin_tally]
  split
  · next e => simp [e]
  · simp

theorem grouping (hu : Uniform j d B) (ht : Twice B) :
    ∃ A : List (Block j d), Valid A ∧ (stack A).length=B.length ∧
      tally (stack A)=tally B := by
  suffices h : ∀ n, B.length≤n → ∃ A : List (Block j d), Valid A ∧
      (stack A).length=B.length ∧ tally (stack A)=tally B from h B.length (by omega)
  intro n
  induction n generalizing B with
  | zero =>
    intro he
    cases B with
    | nil => exact ⟨[],by simp [Valid],rfl,rfl⟩
    | cons => simp at he
  | succ n ih =>
    intro he
    by_cases e : B=[]
    · subst B; exact ⟨[],by simp [Valid],rfl,rfl⟩
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B e
    obtain ⟨t,hb'⟩ := (hu b hb).2
    have he' : hit (separate d j b).2 t=1 := by simp [hb']
    have hn : 0<(bin j t B).length := by
      apply List.length_pos_of_mem (a:=(separate d j b).1)
      exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,by simp [he']⟩,rfl⟩
    have hw := counts t B
    have hz : Twice (away j t B) := by
      intro z
      obtain ⟨x,y,rfl⟩ := unmerge j d z
      rw [away_tally hu]
      split
      · exact .inl rfl
      · exact ht _
    obtain ⟨A,ha,hl,hq⟩ := ih (away_uniform hu t) hz (by omega)
    refine ⟨(bin j t B,(separate d j b).2)::A,?_,?_,reassemble hu hb he' A hq⟩
    · intro a h
      rcases List.mem_cons.mp h with e|e
      · subst a
        refine ⟨bin_pure hu t,?_,hn⟩
        intro x
        change tally (bin j t B) x=0 ∨ tally (bin j t B) x=2
        rw [bin_tally]; exact ht _
      exact ha a e
    change (Lift.tensor (bin j t B) [(separate d j b).2] ++ stack A).length = _
    rw [List.length_append,Lift.len_tensor,hl]
    simpa using hw

/-- The literal common pair positions, with unrestricted singleton
letters off the head. The masks need not follow the same pattern. -/
theorem uniform_floor {M : List (Box (d+j))} (hu : Uniform j d B)
    (h : DawnMix.Mixed B M) (hj : j≤13) : 2^(d+j) ≤ B.length+M.length := by
  have ht : Twice B := by
    intro x
    have := h x
    omega
  obtain ⟨A,v,hl,he⟩ := grouping hu ht
  have hv : DawnMix.Mixed (stack A) M := by
    intro x; rw [he]; exact h x
  rw [←hl]
  exact thirteen v hv hj

end Ternary.Fulmar
