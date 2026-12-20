import Ternary.MixedFiberTriangles

/-! Passing the actual finite five-axis screen. No claim of global liftability. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode

private theorem hitLe (L : List (Box 5)) (b : Box 5) (hb : b ∈ L) (x : Window 5) :
    oddHit x b ≤ count L x := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    rw [count,total_cons]
    rcases List.mem_cons.mp hb with rfl|h
    · omega
    have := ih h
    unfold count at this
    omega

theorem areaFull {Q : Window 5 → Bool} (h : ∀ x, mask P x ≤ mask Q x)
    (b : Box 5) (hb : b ∈ B) : area (mask Q) b = 32 := by
  have s : hits (mask Q) b = fun x => oddHit x b := by
    funext x
    have e := hitLe B b hb x
    rw [count_eq,fast] at e
    have hx := h x
    unfold hits mask at *
    cases hp : P x <;> cases hq : Q x <;> simp [hp,hq] at * <;> omega
  rw [area,s,odd_count]

theorem areaE (b : Box 5) (hb : b ∈ B) : area (mask E) b = 32 :=
  areaFull (fun x => (nesting x).1) b hb

theorem areaU (b : Box 5) (hb : b ∈ B) : area (mask U) b = 32 :=
  areaFull (fun x => Nat.le_trans (nesting x).1 (nesting x).2) b hb

theorem trial : Trial B (mask E) := by
  refine ⟨?_,?_,fun x _ => zero_or_two x,trianglesE,?_,?_,?_,?_⟩
  · intro x; unfold mask; cases E x <;> decide
  · rw [totals.2.2,massE]
  · rw [length]; decide
  · intro b hb; rw [areaE b hb]; decide
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B (by decide)
    exact ⟨b,hb,by rw [areaE b hb]; decide⟩
  · rw [length,massE]; decide

theorem accepted : screen B E = true :=
  (screen_iff B E).mpr ⟨trial,by rw [totals.2.2]; decide⟩

/-- The untrimmed mask has deficit twelve, not merely one. -/
theorem deficit : census 1 1 (mask U) = subtotal (mask U) (count B) + 12 := by
  rw [totals.2.1,massU]

end Ternary.Active.Refine.Foot.Mixed
