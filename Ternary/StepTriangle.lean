import Ternary.StepPrice

/-! Each pair of edges controls the total productivity of the three
children. A separate estimate handles odd families of size at least five. -/
namespace Ternary.Chart.Step
open Lower

variable {d : Nat}

private theorem coord (u : Cut) (a b c : Side)
    (ha : overlap u a = 1) (hb : overlap u b = 1) (hc : overlap u c = 1) :
    diff a b + diff a c + diff b c ≤ isPair a + isPair b := by
  cases a with
  | one r =>
    cases b <;> cases c <;> simp [diff, isPair] <;> grind
  | omitOne r =>
    cases b with
    | one s =>
      cases c <;> simp [diff, isPair]; grind
    | omitOne s =>
      cases c with
      | one t => simp [diff,isPair]; grind
      | omitOne t =>
        cases u with
        | none => revert r s t; decide
        | some v => revert r s t v; decide

private theorem side_bound (i : Fin d) (a b c : Box d)
    (ha : isPair (axis a i) = 1) (hb : isPair (axis b i) = 1)
    (hc : ∀ j : Fin d, j ≠ i → ∃ u : Cut, overlap u (axis a j) = 1 ∧
        overlap u (axis b j) = 1 ∧ overlap u (axis c j) = 1) :
    distance a b + distance a c + distance b c ≤ pairs a + pairs b + 1 := by
  have step (j : Fin d) :
      diff (axis a j) (axis b j) + diff (axis a j) (axis c j) + diff (axis b j) (axis c j) ≤
      isPair (axis a j) + isPair (axis b j) + (if j = i then 1 else 0) := by
    by_cases e : j = i
    · rw [e,ha,hb,ite_eq_left rfl]
      have e (x y : Side) : diff x y ≤ 1 := by cases x <;> cases y <;> simp [diff]; split <;> omega
      exact Nat.add_le_add (Nat.add_le_add (e _ _) (e _ _)) (e _ _)
    · obtain ⟨u, ha, hb, hc'⟩ := hc j e
      rw [ite_eq_right e, Nat.add_zero]
      exact coord _ _ _ _ ha hb hc'
  have h := sumI_mono step
  simp only [sumI_add, sumI_delta, sumI_pairs] at h
  exact h

private theorem symm (a b : Box d) : distance a b = distance b a := by
  unfold distance
  apply congrArg sumI; funext j
  cases axis a j <;> cases axis b j <;> simp [diff, eq_comm]

def endpoint (U : List (Box d)) (i : Fin d) :=
  total U fun b => if U.length = 2 then share (pairs b) (prodN U)*prodAt U i
    else 5040*isPair (axis b i)

private theorem corner (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ht : E.length = 3) (v : Fin 3) {u w : Fin 3}
    (hu : v ≠ u) (hw : v ≠ w) (huw : u ≠ w)
    {a b : Box d} (ha : a ∈ E) (hb : b ∈ E)
    (ea : axis a i = .omitOne u) (eb : axis b i = .omitOne w) :
    0 < distance a b ∧ distance a b ≤ pairs a ∧ distance a b ≤ pairs b ∧
    endpoint (sliceEdges E i v) i =
      share (pairs a) (distance a b) + share (pairs b) (distance a b) := by
  obtain ⟨hl,hd,_⟩ := vertex E i hp he ht v hu hw huw ha hb ea eb
  have hg := prod_triangle E i hp he ht v
  have hm := incident_at ha ea hu
  have hn := incident_at hb eb hw
  have hz : a ≠ b := by intro e; subst b; rw [ea] at eb; exact huw (Side.omitOne.inj eb)
  rw [← hd]
  refine ⟨?_,prod_le _ hm,prod_le _ hn,?_⟩
  · have hh := sumI_ge (prodAt (sliceEdges E i v)) i
    rw [hg] at hh; exact hh
  · simp only [endpoint, hl, ite_true, hg, Nat.mul_one]
    rcases two_entries hl hm hn hz with e | e <;>
      rw [e] <;> simp only [total_cons, total_nil, Nat.add_zero] <;> omega

private theorem three (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ht : E.length = 3)
    (hc : ∀ j : Fin d, j ≠ i → ∃ u : Cut, ∀ b ∈ E, overlap u (axis b j) = 1) :
    50400 ≤ sum3 (fun v => endpoint (sliceEdges E i v) i) := by
  have ho : E.length % 2 = 1 := by omega
  obtain ⟨a, ha, ea⟩ := omit_exists E i hp he ho 0
  obtain ⟨b, hb, eb⟩ := omit_exists E i hp he ho 1
  obtain ⟨c, hd, ec⟩ := omit_exists E i hp he ho 2
  have step {u v w : Box d} (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E) :=
    side_bound i u v w (hp _ hu) (hp _ hv) (by
      intro j hj
      obtain ⟨t,h⟩ := hc j hj
      exact ⟨t,h u hu,h v hv,h w hw⟩)
  have ab := step ha hb hd
  have ac := step ha hd hb
  have bc := step hb hd ha
  rw [symm c b] at ac
  rw [symm b a, symm c a] at bc
  obtain ⟨hz,zb,zc,e₀⟩ := corner E i hp he ht 0 (u := 1) (w := 2)
    (by decide) (by decide) (by decide) hb hd eb ec
  obtain ⟨hy,ya,yc,e₁⟩ := corner E i hp he ht 1 (u := 0) (w := 2)
    (by decide) (by decide) (by decide) ha hd ea ec
  obtain ⟨hx,xa,xb,e₂⟩ := corner E i hp he ht 2 (u := 0) (w := 1)
    (by decide) (by decide) (by decide) ha hb ea eb
  have := triangle hx hy hz xa ya xb zb yc zc ab (by omega) (by omega)
  rw [sum3,e₀,e₁,e₂]
  omega

theorem odd_endpoint (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1)
    (hc : ∀ j : Fin d, j ≠ i → ∃ u : Cut, ∀ b ∈ E, overlap u (axis b j) = 1) :
    50400 ≤ sum3 (fun v => endpoint (sliceEdges E i v) i) := by
  by_cases ht : E.length = 3
  · exact three E i hp he ht hc
  have lower (v : Fin 3) :
      5040*(sliceEdges E i v).length ≤ endpoint (sliceEdges E i v) i := by
    rw [← total_const]
    apply total_le
    intro b hb
    split
    · next hx =>
      have hv := productive_at_two E i hp he ho v hx
      rw [hv, Nat.mul_one]
      apply share_floor _ _ _ (prod_le _ hb)
      have e := sumI_ge (prodAt (sliceEdges E i v)) i
      rw [hv] at e; exact e
    · rw [hp _ (List.mem_filter.mp hb).1,Nat.mul_one]; exact Nat.le_refl _
  have := degree_bounds E i hp he ho 0
  have := deg_sum E i hp
  have := lower 0
  have := lower 1
  have := lower 2
  rw [sum3]
  omega

end Ternary.Chart.Step
