import Ternary.Dimensions

/-!
# Layer bounds with only modular multiplicities

The endpoint and compatibility arguments of Traces, Charging, LayerCharge
and Dual use the double cover condition only through window residues.
We isolate that variant here without changing the exact-cover API.
The unconditional incidence, transport and layer counts are shared.
-/

namespace Ternary.Active
open Lower Chart
variable {d : Nat} {L : List (Box d)}

/-- The trace mass on every window is two modulo four. -/
def Modular (L : List (Box d)) : Prop :=
  ∀ c : Window d, total L (vol c) % 4 = 2

namespace Modular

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

theorem even_units {L : List (Box d)} (h : Modular L) (c : Window d) :
    (units L c).length % 2 = 0 := by
  have hr := residue L c
  rw [h] at hr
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
theorem odd_dir {L : List (Box d)} (h : Modular L) (c : Window d) (hz : units L c = []) :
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
  rw [h, hz, List.length_nil] at hr
  omega

theorem even_degrees (h : Modular L) (c : Window d) (hz : units L c = [])
    (i : Fin d) (hi : axis c i = none) (v : Fin 3) : (sliceEdges (edges L c i) i v).length % 2 = 0 := by
  rw [← child_edges L c hz i hi v]
  exact even_units h _

theorem good_le (h : Modular L) (c : Window d) :
    goodN L c ≤ prodN (units L c) := by
  apply sumI_mono
  intro i
  cases hi : axis c i with
  | none => simp [good, hi]
  | some v =>
    obtain ⟨hp,hr⟩ := restored c i v hi
    let p := put c i none
    change child p i v = c at hr
    rw [← hr, child_good L p i hp v]
    split
    · next h0 =>
      have hz := List.length_eq_zero_iff.mp h0
      split
      · next ht =>
        rw [child_edges L p hz i hp]
        exact Nat.le_of_eq (prod_triangle _ _ (edge_pair L p i) (even_degrees h p hz i hp) ht v).symm
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem compare_line (h : Modular L) (i : Fin d) (c : Window d) (hi : axis c i = none) :
    sum3 (fun v => good L (child c i v) i *
      (3*(units L (child c i v)).length * prodN (units L (child c i v)))) ≤
    sum3 (fun v => good L (child c i v) i * incident (units L (child c i v))) := by
  simp only [child_good L c i hi]
  by_cases hz : units L c = []
  · by_cases ht : (edges L c i).length = 3
    · simp only [hz, List.length_nil, ht, ite_true, Nat.one_mul, child_edges L c hz i hi]
      apply compatibility _ _ (edge_pair L c i) (even_degrees h c hz i hi) ht
      intro j hj
      refine ⟨axis c j, ?_⟩
      intro b hb
      have hp := of_decide_eq_true (List.mem_filter.mp hb).2
      exact edge_compatible i hi hp.1 hp.2 j hj
    · simp [ht, sum3]
  · simp [hz, sum3]

private def endpoint (U : List (Box d)) (i : Fin d) (g : Nat) :=
  total U fun b => if U.length = 2 then 4*g + 6*prodAt U i else 6*isPair (axis b i)

private theorem slice_endpoint (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1) (v : Fin 3) :
    endpoint (sliceEdges E i v) i (if E.length = 3 then 1 else 0) =
      (if E.length = 3 then 10 else 6) * (sliceEdges E i v).length := by
  rw [← total_const]
  unfold endpoint
  have congr (U : List (Box d)) (f g : Box d → Nat) (h : ∀ b ∈ U, f b = g b) :
      total U f = total U g :=
    Nat.le_antisymm (total_le _ _ _ fun b hb => Nat.le_of_eq (h b hb))
      (total_le _ _ _ fun b hb => Nat.le_of_eq (h b hb).symm)
  apply congr
  intro b hb
  have h := hp b (List.mem_filter.mp hb).1
  have hd := degree_bounds E i hp he ho v
  split
  · next ht =>
    rw [productive_at_two E i hp he ho v ht]
    split <;> rfl
  · rw [h]; split <;> omega

private theorem odd_endpoint (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1) :
    60 ≤ sum3 (fun v => endpoint (sliceEdges E i v) i (if E.length = 3 then 1 else 0)) := by
  simp only [sum3, slice_endpoint E i hp he ho, ← Nat.mul_add, deg_sum E i hp]
  have := degree_bounds E i hp he ho 0
  split <;> omega

section
variable (F : Nat → Nat)

private def layerTransfer (L : List (Box d)) (i : Fin d) (c : Window d) :=
  F (stars c + 1) * endpoint (units L c) i (good L c i)

private def layerOut (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => layerTransfer F L i (child c i v)) else 0

private theorem collect_layer (h : Modular L) (c : Window d) :
    60 * F (stars c) ≤ 30 * F (stars c) * (units L c).length +
      sumI (fun i => layerOut F L i c) := by
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho⟩ := odd_dir h c hz
    have ht : 60 * F (stars c) ≤ layerOut F L i c := by
      simp only [layerOut, hi, ite_true, layerTransfer, stars_child c i hi,
        child_good L c i hi, child_edges L c hz i hi, hz, List.length_nil, sum3, ← Nat.mul_add]
      rw [Nat.mul_comm 60]
      exact Nat.mul_le_mul_left _ (odd_endpoint _ _ (edge_pair L c i) (even_degrees h c hz i hi) ho)
    exact Nat.le_trans (Nat.le_trans ht (sumI_ge (fun i => layerOut F L i c) i)) (Nat.le_add_left _ _)
  · have he := even_units h c
    have := List.length_pos_iff.mpr hz
    have hm := Nat.mul_le_mul_left (30 * F (stars c)) (show 2 ≤ (units L c).length by omega)
    omega

private theorem layer_bill (L : List (Box d)) (c : Window d) :
    30 * F (stars c) * (units L c).length + sumI (fun i => layerTransfer F L i c) =
    total (units L c) (fun b => 30 * F (stars c) + F (stars c + 1) *
      (if (units L c).length = 2 then 4 * goodN L c + 6 * prodN (units L c) else 6 * pairs b)) := by
  unfold layerTransfer endpoint
  rw [sumI_mul, sumI_swap, total_plus, total_const, total_scale]
  by_cases h : (units L c).length = 2
  · simp only [h, ite_true, goodN, prodN, sumI_add, sumI_mul]
  · simp only [h, ite_false, sumI_mul, sumI_pairs]

/-- Every nonnegative integral layer profile gives a valid mass inequality. -/
theorem layer_charge (h : Modular L) (F : Nat → Nat) :
    census 1 1 (d := d) (fun c => 60 * F (stars c)) ≤
    census 1 1 (fun c => total (units L c) (fun b => 30 * F (stars c) + F (stars c + 1) *
      (if (units L c).length = 2 then 4 * goodN L c + 6 * prodN (units L c) else 6 * pairs b))) := by
  have hj (i : Fin d) : census 1 1 (layerOut F L i) ≤ census 1 1 (layerTransfer F L i) := by
    have ht := transport 1 1 i (layerTransfer F L i)
    simp only [Nat.one_mul] at ht
    unfold layerOut
    rw [ht]
    apply census_mono
    intro c
    split <;> omega
  have hh := sumI_mono hj
  rw [← census_sumI, ← census_sumI] at hh
  have hu := census_mono 1 1 (collect_layer F h)
  rw [census_add] at hu
  have htotal := Nat.le_trans hu (Nat.add_le_add_left hh _)
  rw [← census_add] at htotal
  simp only [layer_bill] at htotal
  exact htotal

end

theorem layer_compare (h : Modular L) (M : Nat → Nat) :
    census 1 1 (fun c => M (stars c) * (goodN L c *
      (3*(units L c).length * prodN (units L c)))) ≤
    census 1 1 (fun c => M (stars c) * (goodN L c * incident (units L c))) := by
  have hh (i : Fin d) :
      census 1 1 (fun c => M (stars c) * (good L c i *
        (3*(units L c).length * prodN (units L c)))) ≤
      census 1 1 (fun c => M (stars c) * (good L c i * incident (units L c))) := by
    apply grouped 1 1 i
    · intro c hc
      simp [good,hc]
    · intro c hc
      have hs (v : Fin 3) : stars (child c i v) = stars c - 1 := by
        have := stars_child c i hc v
        omega
      simpa only [sum3, hs, Nat.mul_add] using
        Nat.mul_le_mul_left (M (stars c - 1)) (compare_line h i c hc)
  have mulR (f : Fin d → Nat) (r : Nat) : sumI (fun i => f i * r) = sumI f * r := by
    simpa only [Nat.mul_comm r] using sumI_mul r f
  have hk := sumI_mono hh
  rw [← census_sumI, ← census_sumI] at hk
  simp only [sumI_mul, mulR] at hk
  exact hk

theorem bound_one (s : Majorant d) (h : Modular L)
    (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    receipt L s.F c b + s.M (stars c) * (goodN L c * (2*pairs b+1)) ≤
      s.K (pairs b) (stars c) + s.M (stars c) * (goodN L c * (3*prodN (units L c))) := by
  have hg := good_le h c
  unfold receipt
  split
  · exact s.localCap _ _ _ _ (stars_le c) (pairs_le b) hg (prod_le _ hb)
  · next hn =>
    have z (i : Fin d) : prodAt (units L c) i = 0 := by
      unfold prodAt
      split
      · next he => simp [he] at hn
      · rfl
    have he : prodN (units L c) = 0 := by
      unfold prodN
      rw [show prodAt (units L c) = (fun _ => 0) from funext z, sumI_zero]
    rw [show goodN L c = 0 by omega]
    simpa using s.localCap _ _ (pairs b) 0 (stars_le c) (pairs_le b)
      (Nat.zero_le _) (Nat.le_refl _)

theorem bound_all (s : Majorant d) (h : Modular L) :
    census 1 1 (fun c => total (units L c) (receipt L s.F c)) ≤
    census 1 1 (fun c => total (units L c) (fun b => s.K (pairs b) (stars c))) := by
  have aux (c : Window d) :
      total (units L c) (receipt L s.F c) +
        s.M (stars c) * (goodN L c * incident (units L c)) ≤
      total (units L c) (fun b => s.K (pairs b) (stars c)) +
        s.M (stars c) * (goodN L c * (3*(units L c).length * prodN (units L c))) := by
    have he := total_le _ _ _ (bound_one s h c)
    rw [total_plus, total_scale, total_scale] at he
    conv at he => rhs; rw [total_plus, total_const]
    rw [incident, show s.M (stars c) * (goodN L c * (3*(units L c).length * prodN (units L c))) =
      s.M (stars c) * (goodN L c * (3*prodN (units L c))) * (units L c).length by ac_rfl]
    exact he
  have he := census_mono 1 1 aux
  rw [census_add, census_add] at he
  have := layer_compare h s.M
  omega

private theorem box_sum (b : Box d) : census 0 1 (fun c => vol c b) = 2^pairs b := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [census]
    simp only [vol, Nat.zero_mul, Nat.zero_add, Nat.one_mul, census_mul, ih,
      ← Nat.add_mul]
    cases hb : b.1 with
    | one v | omitOne v =>
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl|rfl|rfl <;>
        simp [pairs,hb,overlap,Side.hit,Nat.pow_succ,Nat.mul_comm]

theorem volume (h : Modular L) : 2*3^d ≤ total L (fun b => 2^pairs b) := by
  have he := census_mono 0 1 (fun c => show 2 ≤ total L (vol c) by have := h c; omega)
  rw [census_const,census_total 0 1 L vol] at he
  simp only [box_sum] at he
  exact he

theorem sound {d target : Nat} (s : Certificate d target)
    {L : List (Box d)} (h : Modular L) : target ≤ L.length := by
  have hb := Nat.le_trans (layer_charge h s.F) (bound_all s.toMajorant h)
  rw [layer_total (fun t => 60*s.F t), layer_units] at hb
  have cap := total_le L
    (fun b => s.a*2^pairs b + 2^pairs b*costWeight (d-pairs b) (s.K (pairs b)) 0)
    (fun _ => s.cap) (fun b _ => by
      rw [Nat.mul_comm s.a, ← Nat.mul_add]
      exact s.boxCap _ (pairs_le b))
  rw [total_plus, total_scale, total_const] at cap
  have cap := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left s.a (volume h)) _) cap
  have ht := Nat.lt_of_lt_of_le s.strict
    (Nat.le_trans (Nat.add_le_add_left hb _) cap)
  apply Nat.le_of_not_lt
  intro hn
  exact Nat.not_le_of_lt ht (by
    rw [Nat.mul_comm s.cap]
    exact Nat.mul_le_mul_right _ (by omega))

end Modular
end Ternary.Active
