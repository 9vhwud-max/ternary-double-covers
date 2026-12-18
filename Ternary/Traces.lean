import Ternary.Chart

/-!
# Traces of sizes one and two

Lists here always count occurrences.  An edge has two points and just one
coordinate on which they differ.  We count it on that coordinate only.
-/

namespace Ternary.Chart
open Ternary.Lower

variable {d : Nat}

/-- A singleton trace is a singleton in each coordinate. -/
theorem vol_compatible {c : Window d} {b : Box d} (h : vol c b = 1) (i : Fin d) :
    overlap (axis c i) (axis b i) = 1 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [vol] at h
    have hc : overlap c.1 b.1 = 1 := by
      rcases overlap_cases c.1 b.1 with ht|ht|ht
      · simp [ht] at h
      · exact ht
      · rw [ht] at h; omega
    rw [hc, Nat.one_mul] at h
    cases i using Fin.cases with
    | zero => exact hc
    | succ j => exact ih h j

private theorem vol_classes (c : Window d) (b : Box d) :
    vol c b = 1 ∨ vol c b = 2 ∨ vol c b % 4 = 0 := by
  induction d with
  | zero => exact .inl rfl
  | succ n ih =>
    have ht := ih c.2 b.2
    rw [vol]
    rcases overlap_cases c.1 b.1 with ho|ho|ho <;> rw [ho] <;> omega

private def wideAxis (c : Window d) (b : Box d) (i : Fin d) : Nat :=
  if overlap (axis c i) (axis b i) = 2 then 1 else 0

private theorem no_wide {c : Window d} {b : Box d} (h : vol c b = 1) :
    sumI (wideAxis c b) = 0 := by
  have he : wideAxis c b = fun _ => 0 := by
    funext i
    simp [wideAxis, vol_compatible h i]
  rw [he, sumI_zero]

private theorem unique_wide {c : Window d} {b : Box d} (h : vol c b = 2) :
    sumI (wideAxis c b) = 1 := by
  induction d with
  | zero => simp [vol] at h
  | succ n ih =>
    rw [vol] at h
    change wideAxis c b 0 + sumI (wideAxis c.2 b.2) = 1
    change (if overlap c.1 b.1 = 2 then 1 else 0) + _ = 1
    rcases overlap_cases c.1 b.1 with ho|ho|ho
    · simp [ho] at h
    · rw [ho, Nat.one_mul] at h
      simp [ho, ih h]
    · rw [ho] at h
      have hv : vol c.2 b.2 = 1 := by omega
      simp [ho, no_wide hv]

private theorem overlap_pair (u : Cut) (s : Side) :
    overlap u s = 2 ↔ u = none ∧ isPair s = 1 := by
  cases s with
  | one v | omitOne v =>
    cases u with
    | none => revert v; decide
    | some w => revert v w; decide

private def edgeCount (L : List (Box d)) (c : Window d) (i : Fin d) : Nat :=
  if axis c i = none then (edges L c i).length else 0

private theorem edgeCount_cons (b : Box d) (L : List (Box d)) (c : Window d) :
    sumI (edgeCount (b :: L) c) =
      (if vol c b = 2 then 1 else 0) + sumI (edgeCount L c) := by
  by_cases hv : vol c b = 2
  · have he : edgeCount (b :: L) c = fun i => wideAxis c b i + edgeCount L c i := by
      funext i
      by_cases hs : axis c i = none
      · by_cases hp : isPair (axis b i) = 1 <;>
          simp [edgeCount, edges, hs, wideAxis, overlap_pair, hv, hp, Nat.add_comm]
      · simp [edgeCount, wideAxis, overlap_pair, hs]
    rw [he, sumI_add, unique_wide hv, ite_eq_left hv]
  · have he : edgeCount (b :: L) c = edgeCount L c := by
      funext i
      simp [edgeCount, edges, hv]
    rw [he, ite_eq_right hv, Nat.zero_add]

/-- A count modulo four written in terms of unit traces and the directional edges. -/
private theorem residue (L : List (Box d)) (c : Window d) :
    total L (vol c) % 4 = ((units L c).length + 2 * sumI (edgeCount L c)) % 4 := by
  induction L with
  | nil =>
    have hz : edgeCount [] c = fun _ => 0 := by
      funext i; simp [edgeCount, edges]
    rw [hz, sumI_zero]
    rfl
  | cons b L ih =>
    have hu : (units (b :: L) c).length =
        (if vol c b = 1 then 1 else 0) + (units L c).length := by
      by_cases h : vol c b = 1 <;> simp [units, h, Nat.add_comm]
    rw [hu, total_cons, edgeCount_cons]
    have hc := vol_classes c b
    split <;> split <;> omega

theorem even_units {L : List (Box d)} (h : Double L) (c : Window d) :
    (units L c).length % 2 = 0 := by
  have hr := residue L c
  rw [double_mod h] at hr
  omega

private theorem even_sumI (f : Fin d → Nat) (hf : ∀ i, f i % 2 = 0) :
    sumI f % 2 = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have h₀ := hf 0
    have h₁ := ih (fun i => f i.succ) (fun i => hf i.succ)
    rw [sumI]
    omega

/-- A window with no unit trace must have an odd number of two-point
    traces along at least one free coordinate. -/
theorem odd_dir {L : List (Box d)} (h : Double L) (c : Window d) (hz : units L c = []) :
    ∃ i : Fin d, axis c i = none ∧ (edges L c i).length % 2 = 1 := by
  apply Classical.byContradiction
  intro hn
  have he : sumI (edgeCount L c) % 2 = 0 := by
    apply even_sumI
    intro i
    by_cases hi : axis c i = none
    · have hf : (edges L c i).length % 2 ≠ 1 := fun eq => hn ⟨i, hi, eq⟩
      rw [edgeCount, ite_eq_left hi]; omega
    · rw [edgeCount, ite_eq_right hi]
  have hr := residue L c
  rw [double_mod h, hz, List.length_nil] at hr
  omega

private theorem factor (c : Window d) (b : Box d) (i : Fin d) (v : Fin 3) :
    ∃ t : Nat, vol c b = overlap (axis c i) (axis b i) * t ∧
      vol (child c i v) b = (axis b i).hit v * t := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨vol c.2 b.2, rfl, rfl⟩
    | succ j =>
      obtain ⟨t, ht, hu⟩ := ih c.2 b.2 j
      refine ⟨overlap c.1 b.1 * t, ?_, ?_⟩
      · change overlap c.1 b.1 * vol c.2 b.2 = overlap (axis c.2 j) (axis b.2 j) * _
        rw [ht, Nat.mul_left_comm]
      · change overlap c.1 b.1 * vol (child c.2 j v) b.2 = (axis b.2 j).hit v * _
        rw [hu, Nat.mul_left_comm]

private theorem endpoint (s : Side) (v : Fin 3) (t : Nat)
    (hz : overlap none s * t ≠ 1) :
    s.hit v * t = 1 ↔ s.hit v = 1 ∧ overlap none s * t = 2 ∧ isPair s = 1 := by
  have ht : s.hit v = 0 ∨ s.hit v = 1 := by
    cases s <;> simp only [Side.hit] <;> split <;> omega
  have hw : overlap none s = isPair s + 1 := by
    clear ht hz
    cases s with
    | one a | omitOne a => revert a; decide
  have hp : isPair s = 0 ∨ isPair s = 1 := by cases s <;> simp [isPair]
  rw [hw] at hz ⊢
  rcases hp with hp|hp <;> rw [hp] at hz ⊢ <;>
    rcases ht with ht|ht <;> simp [ht] <;> omega

/-- Exactly the edges incident with a value v give unit traces on that child. -/
theorem child_edges (L : List (Box d)) (c : Window d) (hz : units L c = [])
    (i : Fin d) (hi : axis c i = none) (v : Fin 3) :
    units L (child c i v) = sliceEdges (edges L c i) i v := by
  unfold units at hz ⊢
  rw [sliceEdges, edges, List.filter_filter]
  apply List.filter_congr
  intro b hb
  have h₀ : vol c b ≠ 1 := by
    simpa only [decide_eq_true_iff] using List.filter_eq_nil_iff.mp hz b hb
  obtain ⟨t, ht, hu⟩ := factor c b i v
  rw [hi] at ht
  rw [ht] at h₀
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff, ht, hu]
  exact endpoint (axis b i) v t h₀

private theorem child_other (c : Window d) (i : Fin d) (v : Fin 3)
    (j : Fin d) (hj : j ≠ i) : axis (child c i v) j = axis c j := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ _ => rfl
    | succ a =>
      cases j using Fin.cases with
      | zero => rfl
      | succ z => exact ih c.2 a z (fun e => hj (congrArg Fin.succ e))

/-- All coordinates except that of a two-point edge have singleton overlap. -/
theorem edge_compatible {c : Window d} {b : Box d} (i : Fin d) (hi : axis c i = none)
    (hb : vol c b = 2) (hp : isPair (axis b i) = 1) (j : Fin d) (hj : j ≠ i) :
    overlap (axis c j) (axis b j) = 1 := by
  have hs : ∃ v, (axis b i).hit v = 1 := by
    cases axis b i with
    | one a | omitOne a => revert a; decide
  obtain ⟨v, hv⟩ := hs
  obtain ⟨t, ht, hu⟩ := factor c b i v
  rw [hi] at ht
  have hn : overlap none (axis b i) * t ≠ 1 := by omega
  have hh := (endpoint (axis b i) v t hn).mpr ⟨hv, ht.symm.trans hb, hp⟩
  rw [← child_other c i v j hj]
  exact vol_compatible (hu.trans hh) j

end Ternary.Chart
