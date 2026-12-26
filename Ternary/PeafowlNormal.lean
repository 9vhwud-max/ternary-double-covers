import Ternary.PeafowlCrown

/-! The labelled reconstruction theorem for the omission support. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- Exactly the two endpoints, one word per axis and one per triangle. -/
def Normal (T : α → α → Bool) (w : Tile α) : Prop :=
  w = endpt false ∨ w = endpt true ∨ (∃ i, w = ray T i) ∨
    ∃ a b c, Tri T a b c ∧ w = fan T a b c

theorem Rows.normal [Nonempty α] (R : Rows S T)
    (L : List α) (all : ∀ i, i ∈ L) : S w ↔ Normal T w := by
  constructor
  · intro hw
    let J := L.filter fun j => decide (w j = none)
    have hz (i : α) : i ∈ J ↔ w i = none := by simp [J,all i]
    by_cases e : J = []
    · have d : ∀ i, w i ≠ none := by
        intro i
        intro g
        have u := (hz i).mpr g
        simp [e] at u
      exact (R.only hw d).elim Or.inl (fun p => .inr (.inl p))
    right; right
    rcases R.crown J e with ⟨a,ha,r⟩|⟨a,b,c,f,ha,hb,hc,r⟩
    · exact .inl ⟨a, R.source hw ((hz a).mp ha) true
        (fun j hj => r j ((hz j).mpr hj))⟩
    · refine .inr ⟨a,b,c,f,?_⟩
      have t := fan_marks T a b c
      apply R.pin hw (R.corner f) t.dot true
      · intro j h
        apply (hz j).mp
        rcases (t j).mp h with rfl|rfl|rfl <;> assumption
      · intro j hj n
        have q : ¬On a b c j := fun y => n ((t j).mpr y)
        exact (R.outside (R.corner f) t f (fun v => q (.inl v))
          (fun v => q (.inr (.inl v))) (fun v => q (.inr (.inr v)))).trans
          (congrArg some (r j ((hz j).mpr hj) (fun v => q (.inl v))
            (fun v => q (.inr (.inl v))) (fun v => q (.inr (.inr v)))))
  · rintro (rfl|rfl|⟨i,rfl⟩|⟨a,b,c,f,rfl⟩)
    · exact R.ends _
    · exact R.ends _
    · exact R.row _
    · exact R.corner f

theorem Rows.unique (R : Rows S T) {U : α → α → Bool} (Q : Rows S U) : T = U := by
  funext i j
  by_cases h : i = j
  · subst j
    rw [R.diag,Q.diag]
  have g := R.source (Q.row i) (ray_self U i) true (by
    intro k hk ne
    simp [ray_at U ne] at hk)
  have z := congrFun g j
  simp only [ray_at U h,ray_at T h, Option.some.injEq] at z
  exact z.symm

theorem joint [Nonempty α] (f : Frame S) (L : List α) (all : ∀ i, i ∈ L) :
    ∃ T, Rows S T ∧ (∀ U, Rows S U → U = T) ∧
      (∀ a b c d e, ¬ Bow T a b c d e) ∧ ∀ w, S w ↔ Normal T w := by
  obtain ⟨T,R⟩ := f.rows
  exact ⟨T,R,fun _ Q => Q.unique R,fun _ _ _ _ _ => R.no_bow,fun _ => R.normal L all⟩

end Ternary.Peafowl
