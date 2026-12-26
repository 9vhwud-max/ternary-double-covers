import Ternary.RazorbillLift

/-! Simplicity and the prescribed labelled rows. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

variable (D : Base α) (T : α → α → Bool)

theorem kept {J : Mask α} (h : keep D T J = true) : tileAt D T J ∈ liftList D T :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨J,List.mem_filter.mpr ⟨D.complete _,h⟩,rfl⟩)

theorem listed {w : Tile α} (h : w ∈ liftList D T) :
    w = endpt true ∨ ∃ J, keep D T J = true ∧ w = tileAt D T J := by
  rcases List.mem_cons.mp h with e|v
  · exact .inl e
  · obtain ⟨J,g,k⟩ := List.mem_map.mp v
    exact .inr ⟨J,(List.mem_filter.mp g).2,k.symm⟩

theorem simple [Nonempty α] : (liftList D T).Nodup := by
  rw [liftList,List.nodup_cons]
  refine ⟨?_,distinct_map (D.simple.filter _) (fun _ _ _ _ => injective D T _ _)⟩
  intro m
  obtain ⟨J,_,e⟩ := List.mem_map.mp m
  have z : J = empty α := by
    funext i
    cases h : J i
    · rfl
    · exact False.elim (dot_ne_end ((tile_none D T J i).mpr h) _ e)
  rw [z,tile_empty] at e
  exact ends_differ e

noncomputable def dot (i : α) : Mask α := fun j => decide (j = i)

theorem parity_at {i : α} {A : List α} (hd : A.Nodup) (ha : i ∈ A) (f : α → Bool) :
    parity A (fun j => f j && dot i j) = f i := by
  cases e : f i with
  | true =>
    apply parity_single hd ha
    intro j
    by_cases p : j = i
    · simp [dot,p,e]
    · simp [dot,p]
  | false =>
    apply parity_off
    intro j _
    by_cases p : j = i
    · simp [dot,p,e]
    · simp [dot,p]

theorem flow_dot (i j : α) : flow D T (dot i) j = T i j :=
  parity_at D.nd (D.full i) (fun k => T k j)

theorem tile_dot (i : α) : tileAt D T (dot i) = ray T i := by
  funext j
  by_cases q : i = j
  · subst j
    simp [tileAt,dot]
  rw [ray_at T q]
  unfold tileAt
  rw [flow_dot]
  simp [dot, Ne.symm q]

theorem keep_dot (i : α) : keep D T (dot i) = true := by
  rw [keep_iff]
  intro z pass
  obtain ⟨sub,eq⟩ := (accept_iff _ _ _ _).mp pass
  have h : z i = false := by
    cases e : z i
    · rfl
    · have q : z = dot i := by
        funext j
        apply Bool.eq_iff_iff.mpr
        exact ⟨sub j,fun v => by have k : j = i := of_decide_eq_true v; rwa [k]⟩
      have y := eq i (by simp [dot])
      rw [e,q] at y
      cases flow D T (dot i) i <;> simp_all
  funext j
  cases p : z j
  · rfl
  · have g : j = i := of_decide_eq_true (sub j p)
    rw [g,h] at p
    contradiction

theorem contains_rows (i : α) : ray T i ∈ liftList D T := by
  rw [← tile_dot D T i]
  exact kept _ _ (keep_dot D T i)

end Ternary.Razorbill
