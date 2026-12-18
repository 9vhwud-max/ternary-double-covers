import Ternary.Charging
import Ternary.LayerDefs

/-!
# Charges with arbitrary layer weights

An odd star of size three can use six endpoints of charge ten. Every
larger odd star has at least ten endpoints, each worth at least six.
The layer weight shifts by one when a star is fixed to a letter.
-/

namespace Ternary.Chart
open Lower

variable {d : Nat} {L : List (Box d)}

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

variable (F : Nat → Nat)

private def layerTransfer (L : List (Box d)) (i : Fin d) (c : Window d) :=
  F (stars c + 1) * endpoint (units L c) i (good L c i)

private def layerOut (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => layerTransfer F L i (child c i v)) else 0

private theorem collect_layer (h : Double L) (c : Window d) :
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
theorem layer_charge (h : Double L) (F : Nat → Nat) :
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

end Ternary.Chart
