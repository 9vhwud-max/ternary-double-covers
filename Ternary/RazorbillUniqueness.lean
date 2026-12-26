import Ternary.RazorbillRows

/-! Triangularity at false corners fixes all coefficients. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

def sub (J K : Mask α) : Prop := ∀ i, J i = true → K i = true

def size (D : Base α) (J : Mask α) := (D.axes.filter J).length

theorem size_strict (D : Base α) {J K : Mask α} (h : sub J K) (n : J ≠ K) :
    size D J < size D K := by
  have gap : ∃ i, K i = true ∧ J i = false := by
    by_cases e : ∃ i, K i = true ∧ J i = false
    · exact e
    apply False.elim
    apply n
    funext i
    refine Bool.eq_iff_iff.mpr ⟨h i,?_⟩
    intro k
    cases p : J i
    · exact False.elim (e ⟨i,k,p⟩)
    · rfl
  obtain ⟨i,hi,g⟩ := gap
  have y : i ∈ D.axes.filter K := List.mem_filter.mpr ⟨D.full _,hi⟩
  have f : (fun j => J j && K j) = J := by
    funext j
    cases p : J j
    · rfl
    · simp [h j p]
  have c := thin_list J y g
  rw [List.filter_filter, f] at c
  exact c

def see (J : Mask α) : Tile α :=
  fun i => if J i then some false else none

theorem self_hit (D : Base α) (T : α → α → Bool) (J : Mask α) :
    Meets (tileAt D T J) (see J) := by
  intro i
  cases p : J i <;> simp [p,tileAt,see]

theorem restrict_hit {D : Base α} {T : α → α → Bool} {J K : Mask α}
    (g : Meets (tileAt D T J) (see K)) : sub J K := by
  intro i h
  cases p : K i
  · have v := g i
    simp [tileAt,see,p,h] at v
  · rfl

variable (D : Base α) (T : α → α → Bool)

noncomputable def expansion (f : Mask α → Bool) : List (Tile α) :=
  endpt true :: (D.bits.filter f).map (tileAt D T)

theorem at_point {f : Mask α → Bool} (h : EvenGrid (expansion D T f)) (x : Tile α) :
    parity D.bits (fun J => f J && decide (Meets (tileAt D T J) x)) =
      decide (Meets (endpt true) x) := by
  have q := h x
  unfold expansion sectionAt at q
  rw [parity_card,parity,parity_map,parity_filter] at q
  have v (a b : Bool) (w : (Bool.xor a b).toNat = 0) : b = a := by
    revert a b; decide
  exact v _ _ q

theorem agree_at {f : Mask α → Bool} (h : EvenGrid (expansion D T f)) (K : Mask α)
    (prev : ∀ J, size D J < size D K → f J = keep D T J) :
    f K = keep D T K := by
  by_cases e : f K = keep D T K
  · exact e
  let m := fun J => decide (Meets (tileAt D T J) (see K))
  let F := fun J => Bool.xor (f J && m J) (keep D T J && m J)
  have one : ∀ J, F J = true ↔ J = K := by
    intro J
    by_cases p : J = K
    · subst J
      have g : m K = true := decide_eq_true (self_hit D T K)
      have v (a b : Bool) (n : a ≠ b) : Bool.xor a b = true := by revert a b; decide
      simp [F,g,v _ _ e]
    have u : F J = false := by
      cases q : m J
      · simp [F,q]
      · have k := restrict_hit (of_decide_eq_true q)
        simp [F,prev J (size_strict D k p)]
    simp [u,p]
  have v := parity_single D.simple (D.complete K) F one
  unfold F m at v
  rw [parity_xor,at_point D T h,tally_parity] at v
  simp at v

/-- Unique even choice of the candidate coefficients, pointwise. -/
theorem unique_at {f : Mask α → Bool} (h : EvenGrid (expansion D T f)) (K : Mask α) :
    f K = keep D T K := by
  apply agree_at D T h K
  intro J small
  exact unique_at h J
termination_by size D K
decreasing_by exact small

theorem expansion_iff (f : Mask α → Bool) :
    EvenGrid (expansion D T f) ↔ f = keep D T := by
  constructor
  · exact fun h => funext (unique_at D T h)
  · rintro rfl
    exact even D T

end Ternary.Razorbill
