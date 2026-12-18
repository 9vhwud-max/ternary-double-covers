import Ternary.Chart

/-!
# The three children of a single star

An occurrence in `E` is an edge on the three letters, with its pair label on
axis `i` specifying its endpoints.  All degrees are even.  When the number of
edges is odd, all three labels occur.  We prove the local endpoint charge
and the compatibility inequality before any sum over windows.
-/

namespace Ternary.Chart
open Ternary.Lower

variable {d : Nat}

private theorem two_entries {α : Type} {U : List α} {a b : α} (h : U.length = 2)
    (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    U = [a,b] ∨ U = [b,a] := by
  cases U with
  | nil => contradiction
  | cons x tail =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    grind

theorem deg_sum (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1) :
    (sliceEdges E i 0).length + (sliceEdges E i 1).length +
      (sliceEdges E i 2).length = 2*E.length := by
  induction E with
  | nil => rfl
  | cons b E ih =>
    have hb := hp b List.mem_cons_self
    have h := ih (fun a ha => hp a (List.mem_cons_of_mem b ha))
    cases e : axis b i with
    | one v => simp [e, isPair] at hb
    | omitOne v =>
      have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases h3 with rfl|rfl|rfl <;>
        simp [sliceEdges, e, Side.hit] at h ⊢ <;> omega

private theorem omit_exists (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0) (ho : E.length % 2 = 1) (u : Fin 3) :
    ∃ b ∈ E, axis b i = .omitOne u := by
  apply Classical.byContradiction
  intro h
  have h₁ : sliceEdges E i u = E := by
    apply List.filter_eq_self.mpr
    intro b hb
    have p := hp b hb
    cases e : axis b i with
    | one v => simp [e, isPair] at p
    | omitOne v =>
      have hv : u ≠ v := fun eq => h ⟨b,hb,eq.symm ▸ e⟩
      simp [Side.hit, hv]
  have h₂ := he u
  rw [h₁] at h₂
  omega

private theorem incident_at {E : List (Box d)} {i : Fin d} {b : Box d} {u v : Fin 3}
    (hb : b ∈ E) (e : axis b i = .omitOne u) (h : v ≠ u) : b ∈ sliceEdges E i v := by
  exact List.mem_filter.mpr ⟨hb, by simp [e, Side.hit, h]⟩

theorem degree_bounds (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0) (ho : E.length % 2 = 1) (v : Fin 3) :
    2 ≤ (sliceEdges E i v).length ∧ (sliceEdges E i v).length < E.length := by
  obtain ⟨w,hw⟩ := (by decide : ∀ z : Fin 3, ∃ x : Fin 3, z ≠ x) v
  obtain ⟨_,hb,e⟩ := omit_exists E i hp he ho w
  have h₀ := List.length_pos_of_mem (incident_at hb e hw)
  have h₁ : (sliceEdges E i v).length ≤ E.length := List.length_filter_le _ _
  have h₂ := he v
  omega

theorem productive_at_two (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0) (ho : E.length % 2 = 1) (v : Fin 3)
    (h : (sliceEdges E i v).length = 2) : prodAt (sliceEdges E i v) i = 1 := by
  obtain ⟨u,w,hu,hw,huw⟩ := (by decide :
    ∀ z : Fin 3, ∃ a b : Fin 3, z ≠ a ∧ z ≠ b ∧ a ≠ b) v
  obtain ⟨a,ha,ea⟩ := omit_exists E i hp he ho u
  obtain ⟨b,hb,eb⟩ := omit_exists E i hp he ho w
  have hne : a ≠ b := by
    intro e; subst b; rw [ea] at eb; exact huw (Side.omitOne.inj eb)
  rcases two_entries h (incident_at ha ea hu) (incident_at hb eb hw) hne with e|e <;>
    simp [e, prodAt, diff, ea, eb, huw, Ne.symm huw]

/-- A three-edge parent has a productive pair at each child. -/
theorem prod_triangle (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ht : E.length = 3) (v : Fin 3) : prodAt (sliceEdges E i v) i = 1 := by
  have ho : E.length % 2 = 1 := by omega
  have := degree_bounds E i hp he ho v
  exact productive_at_two E i hp he ho v (by omega)

private theorem count_pairs (U : List (Box d)) (i : Fin d)
    (h : ∀ b ∈ U, isPair (axis b i) = 1) :
    total U (fun b => isPair (axis b i)) = U.length := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    rw [total_cons, h b List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem b ha)), List.length_cons, Nat.add_comm]

private theorem payment (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1) (v : Fin 3) (g : Nat) :
    pay (sliceEdges E i v) i g =
      if (sliceEdges E i v).length = 2 then 2*(1+2*g) else 2*(sliceEdges E i v).length := by
  unfold pay
  split
  · next h => rw [productive_at_two E i hp he ho v h, h]
  · rw [count_pairs (sliceEdges E i v) i (fun b hb => hp b (List.mem_filter.mp hb).1)]

/-- The sum of nine times the endpoint charges is at least eighteen. -/
theorem pay_bound (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1) :
    18 ≤ sum3 (fun v => pay (sliceEdges E i v) i (if E.length = 3 then 1 else 0)) := by
  have h := deg_sum E i hp
  have ha := degree_bounds E i hp he ho 0
  have hb := degree_bounds E i hp he ho 1
  have hc := degree_bounds E i hp he ho 2
  simp only [sum3, payment E i hp he ho]
  grind

private theorem diff_symm (a b : Side) : diff a b = diff b a := by
  cases a <;> cases b <;> simp [diff, eq_comm]

/-- All three edges have unit overlap with the same cut off the triangle
    axis. Hence there are at most two distinct nontrivial labels. -/
private theorem triangle_coord (u : Cut) (a b c : Side)
    (ha : overlap u a = 1) (hb : overlap u b = 1) (hc : overlap u c = 1) :
    3*(diff a b + diff a c + diff b c) ≤ 2*(isPair a + isPair b + isPair c) := by
  cases a with
  | one r =>
    cases b <;> cases c <;> simp [diff, isPair] <;> grind
  | omitOne r =>
    cases b with
    | one s =>
      cases c <;> simp [diff, isPair] <;> grind
    | omitOne s =>
      cases c with
      | one t => simp [diff, isPair]; grind
      | omitOne t =>
        cases u with
        | none => revert r s t; decide
        | some v => revert r s t v; decide

private def distance (a b : Box d) :=
  sumI fun j => diff (axis a j) (axis b j)

/-- The sum of the three productive counts is bounded by the sum of
    all pair-side counts, with an additive term on the triangle axis. -/
private theorem triangle_sum (i : Fin d) (a b c : Box d)
    (ea : axis a i = .omitOne 0) (eb : axis b i = .omitOne 1) (ec : axis c i = .omitOne 2)
    (hc : ∀ j : Fin d, j ≠ i → ∃ u : Cut, overlap u (axis a j) = 1 ∧
        overlap u (axis b j) = 1 ∧ overlap u (axis c j) = 1) :
    3*(distance a b + distance a c + distance b c) ≤
      2*(pairs a + pairs b + pairs c) + 3 := by
  have step (j : Fin d) :
      3*(diff (axis a j) (axis b j) + diff (axis a j) (axis c j) + diff (axis b j) (axis c j)) ≤
      2*(isPair (axis a j) + isPair (axis b j) + isPair (axis c j)) +
        3*(if j = i then 1 else 0) := by
    by_cases e : j = i
    · rw [e, ea, eb, ec, ite_eq_left rfl]; decide
    · obtain ⟨u, ha, hb, hc'⟩ := hc j e
      rw [ite_eq_right e, Nat.mul_zero, Nat.add_zero]
      exact triangle_coord _ _ _ _ ha hb hc'
  have h := sumI_mono step
  simp only [sumI_add, sumI_mul, sumI_delta, sumI_pairs] at h
  exact h

private theorem vertex (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ht : E.length = 3) (v : Fin 3) {u w : Fin 3}
    (hu : v ≠ u) (hw : v ≠ w) (huw : u ≠ w)
    {a b : Box d} (ha : a ∈ E) (hb : b ∈ E)
    (ea : axis a i = .omitOne u) (eb : axis b i = .omitOne w) :
    (sliceEdges E i v).length = 2 ∧ prodN (sliceEdges E i v) = distance a b ∧
    incident (sliceEdges E i v) = 2*(pairs a + pairs b) + 2 := by
  have hne : a ≠ b := by
    intro e; subst b; rw [ea] at eb; exact huw (Side.omitOne.inj eb)
  have h := degree_bounds E i hp he (by omega) v
  have h₂ : (sliceEdges E i v).length = 2 := by omega
  refine ⟨h₂, ?_⟩
  rcases two_entries h₂ (incident_at ha ea hu) (incident_at hb eb hw) hne with e|e
  · rw [e]
    exact ⟨rfl, by simp only [incident, total_cons, total_nil]; omega⟩
  · rw [e]
    constructor
    · unfold prodN distance
      apply congrArg
      funext j
      exact diff_symm _ _
    · simp only [incident, total_cons, total_nil]; omega

/-- Local triangle compatibility. All six endpoints are used here. -/
theorem compatibility (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ht : E.length = 3)
    (hc : ∀ j : Fin d, j ≠ i → ∃ u : Cut, ∀ b ∈ E, overlap u (axis b j) = 1) :
    sum3 (fun v => 3*(sliceEdges E i v).length * prodN (sliceEdges E i v)) ≤
    sum3 (fun v => incident (sliceEdges E i v)) := by
  have ho : E.length % 2 = 1 := by omega
  obtain ⟨a, ha, ea⟩ := omit_exists E i hp he ho 0
  obtain ⟨b, hb, eb⟩ := omit_exists E i hp he ho 1
  obtain ⟨c, hd, ec⟩ := omit_exists E i hp he ho 2
  have h := triangle_sum i a b c ea eb ec (by
    intro j hj
    obtain ⟨u,h⟩ := hc j hj
    exact ⟨u,h a ha,h b hb,h c hd⟩)
  obtain ⟨l₀,p₀,e₀⟩ := vertex E i hp he ht 0 (u := 1) (w := 2)
    (by decide) (by decide) (by decide) hb hd eb ec
  obtain ⟨l₁,p₁,e₁⟩ := vertex E i hp he ht 1 (u := 0) (w := 2)
    (by decide) (by decide) (by decide) ha hd ea ec
  obtain ⟨l₂,p₂,e₂⟩ := vertex E i hp he ht 2 (u := 0) (w := 1)
    (by decide) (by decide) (by decide) ha hb ea eb
  simp only [sum3,l₀,l₁,l₂,p₀,p₁,p₂,e₀,e₁,e₂]
  omega

end Ternary.Chart
