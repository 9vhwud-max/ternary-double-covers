import Ternary.Shop

/-!
# Full squares and blocked directions

A full Boolean square has four good edges. Starting from a box at one
corner, pass to its partner and switch twice along that partner. The
resulting incidence is on a window with at least four unit traces and
exactly four edges along the first direction of the square.

All counts are on lists; no distinctness assumption on the cover is used.
-/
namespace Ternary.Chart
open Lower

namespace Square
variable {d : Nat} {L : List (Box d)}

/-- On a pair, this is the missing letter. -/
def away : Side → Fin 3
  | .one v | .omitOne v => v

private theorem escape {s : Side} (h : isPair s = 1) : s.hit (away s) = 0 := by
  cases s <;> simp_all [isPair, Side.hit, away]

theorem mutual_hit {s t : Side} (h : diff s t = 1) :
    isPair s = 1 ∧ isPair t = 1 ∧ t.hit (away s) = 1 ∧
    s.hit 0*t.hit 0 + s.hit 1*t.hit 1 + s.hit 2*t.hit 2 = 1 := by
  cases s <;> cases t <;> simp [diff] at h
  rename_i a b
  revert a b
  decide

private theorem pair_meet {s t : Side} (hs : isPair s = 1) (ht : isPair t = 1) :
    ∃ v : Fin 3, s.hit v = 1 ∧ t.hit v = 1 := by
  cases s <;> cases t <;> simp [isPair] at hs ht
  rename_i a b
  revert a b
  decide

private theorem opposite {s t : Side} (h : diff s t = 1) : diff t s = 1 := by
  cases s <;> cases t <;> simp [diff] at *
  grind

theorem labels {U : List (Box d)} {i : Fin d} {a b : Box d}
    (hp : prodAt U i = 1) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    diff (axis a i) (axis b i) = 1 := by
  unfold prodAt at hp
  split at hp
  · next _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have := opposite hp
    grind
  · contradiction

theorem good_shape {U : List (Box d)} {i : Fin d}
    (h : prodAt U i = 1) :
    U.length = 2 ∧ ∀ b ∈ U, isPair (axis b i) = 1 := by
  unfold prodAt at h
  split at h
  · next _ _ _ =>
    obtain ⟨ha, hb, -⟩ := mutual_hit h
    simp [ha, hb]
  · contradiction

private theorem prod_at_mem {b : Box d} {c : Window d}
    (hb : b ∈ units L c) : vol c b = 1 :=
  of_decide_eq_true (List.mem_filter.mp hb).2

private theorem coordinate_factor (c : Window d) (b : Box d) (i : Fin d) :
    ∃ t, ∀ u, vol (put c i u) b = overlap u (axis b i) * t := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨vol c.2 b.2, fun _ => rfl⟩
    | succ j =>
      obtain ⟨t, ht⟩ := ih c.2 b.2 j
      refine ⟨overlap c.1 b.1 * t, fun u => ?_⟩
      change overlap c.1 b.1 * vol (put c.2 j u) b.2 = overlap u (axis b.2 j) * _
      rw [ht, Nat.mul_left_comm]

private theorem same_good (L : List (Box d)) (c : Window d) (i : Fin d)
    (hg : good L c i = 1) (v : Fin 3) : good L (child c i v) i = 1 := by
  simp only [good] at hg
  simp only [good, child, axis_put_self, put_twice, Option.some_ne_none,
    ite_false]
  split at hg
  · contradiction
  · exact hg

theorem good_prod (h : Double L) (c : Window d) (i : Fin d)
    (hg : good L c i = 1) : prodAt (units L c) i = 1 := by
  have hn : axis c i ≠ none := by intro e; simp [good, e] at hg
  obtain ⟨v, hx⟩ := Option.ne_none_iff_exists'.mp hn
  have h₀ : axis (put c i none) i = none := axis_put_self c i _
  have hz : units L (put c i none) = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [good, ite_eq_right hn] at hg
    split at hg
    · assumption
    · contradiction
  have he : (edges L (put c i none) i).length = 3 := by
    simp [good, hn, hz] at hg
    exact hg
  have hc : child (put c i none) i v = c := by
    rw [child, put_twice, ← hx, put_back]
  have hu := child_edges L _ hz i h₀ v
  rw [hc] at hu
  rw [hu]
  exact prod_triangle _ _ (edge_pair L _ i) (even_degrees h _ hz i h₀) he v

theorem to_child (c : Window d) (i : Fin d) (b : Box d)
    (hb : b ∈ units L c) (v : Fin 3) (hv : (axis b i).hit v = 1) :
    b ∈ units L (child c i v) := by
  obtain ⟨t, ht⟩ := coordinate_factor c b i
  have he := ht (axis c i)
  rw [put_back, vol_compatible (prod_at_mem hb), prod_at_mem hb, Nat.one_mul] at he
  apply List.mem_filter.mpr
  refine ⟨(List.mem_filter.mp hb).1, ?_⟩
  simp [child, ht, overlap, hv, ← he]

private theorem from_child (c : Window d) (i : Fin d) (b : Box d)
    {v : Fin 3} (hb : b ∈ units L (child c i v)) (w : Fin 3)
    (hw : (axis b i).hit w = 1) : b ∈ units L (child c i w) := by
  have ht := to_child _ i _ hb w hw
  simp only [child, put_twice] at ht
  exact ht

private theorem choose (s : Side) (t : Cut) (v : Fin 3)
    (hs : isPair s = 1) (ht : overlap t s = 1) (hv : s.hit v = 1) :
    some v = t ∨ some v = switch s t := by
  cases s with
  | one _ => contradiction
  | omitOne u =>
    clear hs
    cases t with
    | none =>
      revert u v
      decide
    | some w =>
      revert u v w
      decide

private theorem hit_child (c : Window d) (i : Fin d) (b : Box d)
    (hb : b ∈ units L c) (hp : isPair (axis b i) = 1) {v : Fin 3}
    (hv : (axis b i).hit v = 1) :
    child c i v = c ∨ child c i v = flip b c i := by
  rcases choose _ _ _ hp (vol_compatible (prod_at_mem hb) i) hv with e|e
  · exact Or.inl (by rw [child, e, put_back])
  · exact Or.inr (by rw [child, e, flip])

private theorem switch_away (s t : Side) (v : Cut)
    (h : diff s t = 1) (hs : overlap v s = 1) (ht : overlap v t = 1) :
    switch t v = some (away s) := by
  cases s <;> cases t <;> simp [diff] at h
  rename_i a b
  cases v with
  | none => revert a b; decide
  | some v => revert a b v; decide

/-- At a corner good in directions i and j, move to the missing
j-letter. Both new boxes there must have i-sides different from b if
the other j-corner has good i too. -/
private theorem side_step (h : Double L) (c : Window d) (i j : Fin d)
    (b : Box d) (hb : b ∈ units L c) (hi : good L c i = 1)
    (hj : good L c j = 1) (hk : good L (flip b c j) i = 1) :
    let u := units L (child c j (away (axis b j)))
    u.length = 2 ∧ ∀ a ∈ u, diff (axis b i) (axis a i) = 1 := by
  let w := away (axis b j)
  have hp := (good_shape (good_prod h c j hj)).2 b hb
  have hu := good_shape (good_prod h _ j (same_good L c j hj w))
  refine ⟨hu.1, ?_⟩
  intro a ha
  obtain ⟨v,hv,hv'⟩ := pair_meet hp (hu.2 a ha)
  have hg : good L (child c j v) i = 1 := by
    rcases hit_child _ _ _ hb hp hv with e|e <;> rw [e] <;> assumption
  apply labels (good_prod h _ _ hg) (to_child _ j b hb v hv) (from_child _ j _ ha v hv')
  intro e
  subst a
  have ht := vol_compatible (prod_at_mem ha) j
  rw [child_axis, overlap, escape hp] at ht
  contradiction

private def unitFlag (n : Nat) := if n = 1 then 1 else 0

private theorem pair_two {s : Side} (h : isPair s = 1) : overlap none s = 2 := by
  cases s with
  | one _ => contradiction
  | omitOne x => revert x; decide

private theorem sibling_counts {b a : Side} (t : Nat) (hp : isPair b = 1)
    (ht : ∀ v, b.hit v = 1 → a.hit v * t = 1 → diff b a = 1) :
    sum3 (fun v => b.hit v * unitFlag (a.hit v * t)) =
        (if overlap none a * t = 2 ∧ isPair a = 1 then 1 else 0) ∧
    (if overlap none a * t = 2 ∧ isPair a = 1 then 1 else 0) ≤
      unitFlag (a.hit (away b) * t) := by
  by_cases hd : diff b a = 1
  · obtain ⟨_,ha,hu,hg⟩ := mutual_hit hd
    have hn := pair_two ha
    by_cases h : t = 1
    · have z (v : Fin 3) : unitFlag (a.hit v * t) = a.hit v := by
        rw [h, Nat.mul_one]
        cases a <;> simp [Side.hit, unitFlag] <;> split <;> rfl
      simp only [sum3, z]
      simp [hg, hn, ha, hu, h]
    · have z (v : Fin 3) : unitFlag (a.hit v * t) = 0 := by
        rcases overlap_cases (some v) a with ht|ht|ht <;>
          rw [overlap] at ht <;> simp [unitFlag, ht] <;> omega
      simp only [sum3, z, hn, ha]
      split <;> omega
  · have z (v : Fin 3) : b.hit v * unitFlag (a.hit v * t) = 0 := by
      by_cases hh : b.hit v = 1
      · have hn : a.hit v * t ≠ 1 := fun hu => hd (ht v hh hu)
        simp [unitFlag, hn]
      · have hz : b.hit v = 0 := by
          cases b <;> simp [Side.hit] at hh ⊢ <;> assumption
        rw [hz, Nat.zero_mul]
    have he : ¬(overlap none a * t = 2 ∧ isPair a = 1) := by
      rintro ⟨he,ha⟩
      have hn := pair_two ha
      rw [hn] at he
      obtain ⟨v,hv,hv'⟩ := pair_meet hp ha
      exact hd (ht v hv (by rw [hv']; omega))
    simp only [sum3, z, ite_eq_right he]
    simp

private theorem line_count (c : Window d) (i : Fin d) (b : Side) (hp : isPair b = 1)
    (hs : ∀ v, b.hit v = 1 → ∀ a ∈ units L (child c i v), diff b (axis a i) = 1) :
    sum3 (fun v => b.hit v * (units L (child c i v)).length) =
        (edges L (put c i none) i).length ∧
    (edges L (put c i none) i).length ≤ (units L (child c i (away b))).length := by
  induction L with
  | nil => simp [sum3, units, edges]
  | cons a L ih =>
    have ht (v : Fin 3) (hv : b.hit v = 1) (h : vol (child c i v) a = 1) :
        diff b (axis a i) = 1 :=
      hs v hv a (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true h⟩)
    have hh := ih (fun v hv x hx => hs v hv x (List.mem_filter.mpr
      ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩))
    obtain ⟨t,hu⟩ := coordinate_factor c a i
    have hz := sibling_counts t hp (a := axis a i)
      (by simpa only [child, hu, overlap] using ht)
    have addUnit (v : Fin 3) :
        (units (a::L) (child c i v)).length =
          unitFlag ((axis a i).hit v * t) + (units L (child c i v)).length := by
      simp only [units, List.filter_cons, child, hu, overlap, unitFlag, decide_eq_true_eq]
      split <;> simp [Nat.add_comm]
    have addEdge : (edges (a::L) (put c i none) i).length =
        (if overlap none (axis a i) * t = 2 ∧ isPair (axis a i) = 1 then 1 else 0)
        + (edges L (put c i none) i).length := by
      simp only [edges, List.filter_cons, hu, decide_eq_true_eq]
      split <;> simp [Nat.add_comm]
    simp only [sum3, addUnit, addEdge, Nat.mul_add] at hz hh ⊢
    omega

private theorem line_high (c : Window d) (i : Fin d) (b : Side) (hp : isPair b = 1)
    (hs : ∀ v, b.hit v = 1 →
      (units L (child c i v)).length = 2 ∧
      ∀ a ∈ units L (child c i v), diff b (axis a i) = 1) :
    let w := child c i (away b)
    4 ≤ (units L w).length ∧ (edges L (put w i none) i).length = 4 := by
  have he := line_count c i b hp (L := L) (fun v hv => (hs v hv).2)
  have hf (v : Fin 3) : b.hit v * (units L (child c i v)).length = b.hit v * 2 := by
    by_cases h : b.hit v = 1
    · rw [(hs v h).1]
    · have ht : b.hit v = 0 := by
        cases b <;> simp [Side.hit] at h ⊢ <;> assumption
      rw [ht, Nat.zero_mul, Nat.zero_mul]
  have hn := pair_two hp
  rw [overlap] at hn
  simp only [sum3, hf] at he
  have hu : (edges L (put (child c i (away b)) i none) i).length =
      (edges L (put c i none) i).length := by rw [child, put_twice]
  exact ⟨by omega, by omega⟩

end Square

open Square
variable {d : Nat} {L : List (Box d)}

private theorem forced_side (s t r : Side) (v : Cut)
    (hs : diff s t = 1) (ha : diff s r = 1)
    (ht : overlap v t = 1) (hr : overlap v r = 1) (hv : overlap v s = 1) : r = t := by
  cases s <;> cases t <;> cases r <;> simp [diff] at hs ha
  rename_i x y z
  cases v with
  | none => revert x y z; decide
  | some u => revert x y z u; decide

/-- Both arms of a full square keep a two-element column at the far
letter. At the near letter the two occurrences have the same side. -/
theorem full_panel (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (b p : Box d) (hu : units L c = [b,p] ∨ units L c = [p,b])
    (hi : good L c i = 1) (hj : good L c j = 1)
    (hij : good L (flip b c i) j = 1) (hji : good L (flip b c j) i = 1) :
    let w := flip p (flip p c i) j
    4 ≤ (units L w).length ∧ (edges L (put w i none) i).length = 4 ∧
    isPair (axis p i) = 1 ∧ isPair (axis p j) = 1 ∧
    (units L (child w i (away (axis p i)))).length = 2 ∧
    (∀ a ∈ units L (flip p w i), axis a i = axis p i) := by
  have hb : b ∈ units L c := by rcases hu with hu|hu <;> simp [hu]
  have hp : p ∈ units L c := by rcases hu with hu|hu <;> simp [hu]
  have hd (k : Fin d) (hg : good L c k = 1) : diff (axis b k) (axis p k) = 1 := by
    have ht := good_prod h c k hg
    rcases hu with hu|hu <;> rw [hu, prodAt] at ht
    · exact ht
    · exact opposite ht
  have ht (k : Fin d) (hg : good L c k = 1) :
      switch (axis p k) (axis c k) = some (away (axis b k)) :=
    switch_away _ _ _ (hd k hg)
      (vol_compatible (prod_at_mem hb) k) (vol_compatible (prod_at_mem hp) k)
  have hs := mutual_hit (hd i hi)
  have hf := mutual_hit (hd j hj)
  let u := child c j (away (axis b j))
  have he : flip p (flip p c i) j = child u i (away (axis b i)) := by
    unfold flip
    rw [axis_put_other c i j _ hne, ht i hi, ht j hj, put_comm _ i j _ _ hne]
    rfl
  have hu (v : Fin 3) (hv : (axis b i).hit v = 1) :
      (units L (child u i v)).length = 2 ∧
      ∀ a ∈ units L (child u i v), diff (axis b i) (axis a i) = 1 := by
    have hvb := to_child _ _ _ hb v hv
    have hvi := same_good L c i hi v
    have hvj : good L (child c i v) j = 1 := by
      rcases hit_child _ _ _ hb hs.1 hv with e|e <;> rw [e] <;> assumption
    have hvk : good L (flip b (child c i v) j) i = 1 := by
      unfold child flip
      rw [axis_put_other c i j _ hne, put_comm _ i j _ _ hne]
      exact same_good L _ i hji v
    have he' : child u i v = child (child c i v) j (away (axis b j)) := by
      unfold u child
      rw [put_comm _ j i _ _ (Ne.symm hne)]
    rw [he']
    exact side_step h _ i j b hvb hvi hvj hvk
  have hu' := line_high (L := L) u i (axis b i) hs.1 hu
  simp only [he]
  refine ⟨hu'.1, hu'.2, hs.2.1, hf.2.1, ?_, ?_⟩
  · rw [child, child, put_twice]
    exact (hu _ (mutual_hit (opposite (hd i hi))).2.2.1).1
  · have e : flip p (child u i (away (axis b i))) i = u := by
      rw [← he, flip_comm p c i j, flip_back]
      unfold flip
      rw [ht j hj]
      rfl
    rw [e]
    intro a ha
    have hiz := side_step h c i j b hb hi hj hji
    have hv := vol_compatible (prod_at_mem ha) i
    unfold u child at hv
    rw [axis_put_other _ j i _ (Ne.symm hne)] at hv
    exact forced_side _ _ _ _ (hd i hi) (hiz.2 a ha)
      (vol_compatible (prod_at_mem hp) i) hv (vol_compatible (prod_at_mem hb) i)

/-- A partner switch in both coordinates from a full square reaches
a high window with a blocked first direction. -/
theorem full_local (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (b p : Box d) (hu : units L c = [b,p] ∨ units L c = [p,b])
    (hi : good L c i = 1) (hj : good L c j = 1)
    (hij : good L (flip b c i) j = 1) (hji : good L (flip b c j) i = 1) :
    let w := flip p (flip p c i) j
    4 ≤ (units L w).length ∧ (edges L (put w i none) i).length = 4 ∧
    isPair (axis p i) = 1 ∧ isPair (axis p j) = 1 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := full_panel h c i j hne b p hu hi hj hij hji
  exact ⟨h1,h2,h3,h4⟩

private theorem rect_pair (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (b p : Box d) (hu : units L c = [b,p] ∨ units L c = [p,b]) :
    rectangle L b c i j ≤ isPair (axis p i) * ex L (flip p (flip p c i) j) i * isPair (axis p j) := by
  have alt (x : Window d) (k : Fin d) : good L x k = 0 ∨ good L x k = 1 := by
    unfold good
    split
    · exact Or.inl rfl
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  unfold rectangle
  rcases alt c i with ei|ei
  · simp [ei]
  rcases alt c j with ej|ej
  · simp [ej]
  rcases alt (flip b c i) j with ea|ea
  · simp [ea]
  rcases alt (flip b c j) i with eb|eb
  · simp [eb]
  obtain ⟨en, em, ep, eq⟩ := full_local h c i j hne b p hu ei ej ea eb
  have et : (units L (flip p (flip p c i) j)).length ≠ 2 := by omega
  simp [ex, ei, ej, ea, eb, em, ep, eq, et]

theorem rectangle_bound (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j) :
    total (units L c) (fun b => rectangle L b c i j) ≤
      total (units L c) (fun p => isPair (axis p i) * ex L (flip p (flip p c i) j) i * isPair (axis p j)) := by
  by_cases hi : good L c i = 1
  · have he := (good_shape (good_prod h c i hi)).1
    obtain ⟨b,p,hu⟩ : ∃ b p, units L c = [b,p] := by
      generalize units L c = us at he ⊢
      cases us with
      | nil => contradiction
      | cons a tail =>
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj he)
        exact ⟨a,v,rfl⟩
    have hb := rect_pair h c i j hne b p (.inl hu)
    have hp := rect_pair h c i j hne p b (.inr hu)
    rw [hu]
    simp only [total_cons, total_nil, Nat.add_zero]
    omega
  · have hz : good L c i = 0 := by
      unfold good at hi ⊢
      split <;> grind
    apply total_le
    intro b _
    simp [rectangle, hz]

end Ternary.Chart
