import Ternary.PeafowlFrame

/-! The skew law and rigidity at an extreme vertex. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem ray_ne (T : α → α → Bool) (h : i ≠ j) : ray T i ≠ ray T j := by
  intro g
  have z := congrFun g j
  simp [ray_at T h] at z

theorem dot_ne_end (hw : w i = none) (t : Bool) : w ≠ endpt t := by
  intro g
  simp [g, endpt] at hw

theorem Rows.skew (R : Rows S T) (h : i ≠ j) : T i j = !T j i := by
  have diff : T i j ≠ T j i := by
    intro g
    have m : Together (endpt (T i j)) (ray T i) (ray T j) := by
      intro k
      by_cases a : i = k
      · subst k
        exact Or.inr (Or.inl (by rw [ray_at T (Ne.symm h)]; exact congrArg some g))
      by_cases b : j = k
      · subst k
        exact Or.inl (by rw [ray_at T h]; rfl)
      exact binary (by simp [endpt]) (by simp [ray_at T a]) (by simp [ray_at T b])
    have z := R.flat (R.ends (T i j)) (R.row i) (R.row j) m
    exact ray_ne T h (z.left (Ne.symm (dot_ne_end (ray_self T i) _))
      (Ne.symm (dot_ne_end (ray_self T j) _)))
  cases a : T i j <;> cases b : T j i <;> simp_all

/-- A source (or sink) inside the omitted positions pins the whole word. -/
theorem Frame.pin (f : Frame S) (hw : S w) (hv : S v)
    (hi : v i = none) (t : Bool)
    (sub : ∀ j, v j = none → w j = none)
    (same : ∀ j, w j = none → v j ≠ none → v j = some t) : w = v := by
  have m : Together (endpt t) w v := by
    intro j
    by_cases a : v j = none
    · exact Or.inr (Or.inr ((sub j a).trans a.symm))
    by_cases b : w j = none
    · exact Or.inr (Or.inl (same j b a).symm)
    exact binary (by simp [endpt]) b a
  exact (f.flat (f.ends t) hw hv m).left (Ne.symm (dot_ne_end (sub i hi) t))
    (Ne.symm (dot_ne_end hi t))

theorem Rows.source (R : Rows S T) (hw : S w) (hi : w i = none)
    (t : Bool) (ht : ∀ j, w j = none → i ≠ j → T i j = t) : w = ray T i := by
  apply R.pin hw (R.row i) (ray_self T i) t
  · intro j hj
    by_cases h : i = j
    · exact h ▸ hi
    · simp [ray_at T h] at hj
  · intro j hj h
    have g : i ≠ j := by rintro rfl; exact h (ray_self T _)
    rw [ray_at T g, ht j hj g]

theorem Rows.again (R : Rows S T) (hw : S w) (hi : w i = none)
    (hj : w j = none) (ne : i ≠ j) :
    ∃ k, w k = none ∧ k ≠ i ∧ k ≠ j ∧ T i k ≠ T i j := by
  by_cases he : ∃ k, w k = none ∧ k ≠ i ∧ k ≠ j ∧ T i k ≠ T i j
  · exact he
  have g := R.source hw hi (T i j) (by
    intro k hk g
    by_cases y : T i k = T i j
    · exact y
    have z : k ≠ j := by rintro rfl; exact y rfl
    exact False.elim (he ⟨k, hk, Ne.symm g, z, y⟩))
  simp [g, ray_at T ne] at hj

structure Tri (T : α → α → Bool) (a b c : α) : Prop where
  ab : T a b = true
  bc : T b c = true
  ca : T c a = true

theorem Tri.turn (h : Tri T a b c) : Tri T b c a :=
  ⟨h.bc, h.ca, h.ab⟩

theorem Tri.ne (h : Tri T a b c) (R : Rows S T) : a ≠ b := by
  rintro rfl
  have k := h.ab
  simp [R.diag] at k

theorem Tri.back (h : Tri T a b c) (R : Rows S T) : T b a = false := by
  rw [R.skew (Ne.symm (h.ne R)), h.ab]
  rfl

end Ternary.Peafowl
