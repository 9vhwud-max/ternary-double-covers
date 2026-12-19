import Ternary.Shop

/-!
# Endpoint charges with a rebate for four-edge directions

For the flag moment the scale is 768. A triangle gives six endpoints of cost 256. A
larger odd parent has at most two endpoints at degree two; their cost
is 100 (or 108), and at least eight other endpoints cost 167 (or 165). A direction with
four edges cannot arise in this argument and can be excluded entirely.
-/
namespace Ternary.Chart.Peak
open Lower
variable {d : Nat} {L : List (Box d)}

private def light (next : Bool) := if next then 108 else 100
private def bonus (next : Bool) := if next then 148 else 156
private def heavy (next : Bool) := if next then 165 else 167

private def fee (next : Bool) (U : List (Box d)) (i : Fin d) (g x : Nat) (b : Box d) :=
  if U.length = 2 then (light next)*prodAt U i + (bonus next)*g else (heavy next)*(isPair (axis b i) * (1-x))

private theorem slice_fee (next : Bool) (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1) (v : Fin 3) (g : Nat) :
    total (sliceEdges E i v) (fee next (sliceEdges E i v) i g 0) =
      if (sliceEdges E i v).length = 2 then 2*((light next)+(bonus next)*g) else (heavy next)*(sliceEdges E i v).length := by
  unfold fee
  by_cases h : (sliceEdges E i v).length = 2
  · simp only [productive_at_two E i hp he ho v h, h, ite_true, total_const]
    omega
  · simp only [h, ite_false, Nat.sub_zero, Nat.mul_one]
    rw [← total_const]
    exact Nat.le_antisymm
      (total_le _ _ _ (fun b hb => by rw [hp b (List.mem_filter.mp hb).1, Nat.mul_one]; exact Nat.le_refl _))
      (total_le _ _ _ (fun b hb => by rw [hp b (List.mem_filter.mp hb).1, Nat.mul_one]; exact Nat.le_refl _))

private theorem odd_fee (next : Bool) (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1)
    (he : ∀ v, (sliceEdges E i v).length % 2 = 0)
    (ho : E.length % 2 = 1) :
    1536 ≤ sum3 (fun v => total (sliceEdges E i v)
      (fee next (sliceEdges E i v) i (if E.length = 3 then 1 else 0) 0)) := by
  have h := deg_sum E i hp
  have ha := degree_bounds E i hp he ho 0
  have hb := degree_bounds E i hp he ho 1
  have hc := degree_bounds E i hp he ho 2
  simp only [sum3, slice_fee next E i hp he ho]
  cases next <;> simp only [light,bonus,heavy,Bool.false_eq_true,ite_true,ite_false] <;> grind

private def remit (next : Bool) (L : List (Box d)) (i : Fin d) (c : Window d) :=
  total (units L c) (fee next (units L c) i (good L c i) (ex L c i))

private def demand (next : Bool) (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => remit next L i (child c i v)) else 0

private theorem fee_bound (next : Bool) (h : Double L) (c : Window d) :
    1536 ≤ 768 * (units L c).length + sumI (fun i => demand next L i c) := by
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho⟩ := odd_dir h c hz
    have hx (v : Fin 3) : ex L (child c i v) i = 0 := by
      have hn : (edges L c i).length ≠ 4 := by omega
      simp [ex, undo_child c i v hi, hn]
    have ht : 1536 ≤ demand next L i c := by
      simp only [demand, hi, ite_true, remit, hx, child_good L c i hi,
        child_edges L c hz i hi, hz, List.length_nil]
      exact odd_fee next _ _ (edge_pair L c i) (even_degrees h c hz i hi) ho
    exact Nat.le_trans (Nat.le_trans ht (sumI_ge (fun i => demand next L i c) i)) (Nat.le_add_left _ _)
  · have he := even_units h c
    have := List.length_pos_iff.mpr hz
    omega

private theorem reconcile (next : Bool) (L : List (Box d)) (c : Window d) (b : Box d) :
    sumI (fun i => fee next (units L c) i (good L c i) (ex L c i) b)
        + (heavy next) * excluded L c b =
      if (units L c).length = 2 then (light next)*prodN (units L c)+(bonus next)*goodN L c else (heavy next)*pairs b := by
  unfold fee excluded
  by_cases h : (units L c).length = 2
  · simp only [ex, h, ite_true, Nat.mul_zero, sumI_zero, Nat.add_zero, prodN,
      goodN, sumI_add, sumI_mul]
  · simp only [h, ite_false]
    rw [← sumI_mul, ← sumI_add, ← sumI_pairs, ← sumI_mul]
    apply congrArg sumI
    funext i
    simp only [ex, h, ite_false]
    split <;> simp

private theorem remit_sum (next : Bool) (L : List (Box d)) (c : Window d) :
    sumI (fun i => remit next L i c) + (heavy next)*total (units L c) (excluded L c) =
      total (units L c) (fun b => if (units L c).length = 2 then
        (light next)*prodN (units L c)+(bonus next)*goodN L c else (heavy next)*pairs b) := by
  unfold remit
  rw [sumI_swap, ← total_scale, ← total_plus]
  exact congrArg (total _) (funext (reconcile next L c))

theorem adjusted (next : Bool) (P Q : Nat) (h : Double L) :
    1536*Q*(P+3*Q)^d + (heavy next)*P*census P Q (fun c => total (units L c) (excluded L c)) ≤
      768*Q*census P Q (fun c => (units L c).length) +
      P*census P Q (fun c => total (units L c) (fun b => if (units L c).length=2
        then (light next)*prodN (units L c)+(bonus next)*goodN L c else (heavy next)*pairs b)) := by
  have hj (i : Fin d) : Q*census P Q (demand next L i) ≤ P*census P Q (remit next L i) := by
    unfold demand
    rw [transport]
    apply Nat.mul_le_mul_left
    apply census_mono
    intro c
    split <;> omega
  have hh := sumI_mono hj
  rw [sumI_mul, sumI_mul, ← census_sumI P Q (demand next L),
    ← census_sumI P Q (remit next L)] at hh
  have hu := census_mono P Q (fee_bound next h)
  rw [census_const, census_add, census_mul] at hu
  have hm := Nat.mul_le_mul_left Q hu
  simp only [← remit_sum next L, census_add, census_mul]
  grind

theorem revised (P Q : Nat) (h : Double L) :
    1536*Q*(P+3*Q)^d + 167*P*census P Q (fun c => total (units L c) (excluded L c)) ≤
      768*Q*census P Q (fun c => (units L c).length) +
      P*census P Q (fun c => total (units L c) (fun b => if (units L c).length=2
        then 100*prodN (units L c)+156*goodN L c else 167*pairs b)) :=
  adjusted false P Q h

theorem gram_charge (P Q : Nat) (h : Double L) :
    1536*Q*(P+3*Q)^d + 165*P*census P Q (fun c => total (units L c) (excluded L c)) ≤
      768*Q*census P Q (fun c => (units L c).length) +
      P*census P Q (fun c => total (units L c) (fun b => if (units L c).length=2
        then 108*prodN (units L c)+148*goodN L c else 165*pairs b)) :=
  adjusted true P Q h

end Ternary.Chart.Peak
