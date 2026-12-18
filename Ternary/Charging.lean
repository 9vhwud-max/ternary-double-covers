import Ternary.Traces
import Ternary.Local
import Ternary.Marginal

/-! Charge every empty window to a single star; compare all good stars
    on their complete three-child fibres. All quantities are integers. -/
namespace Ternary.Chart
open Lower
variable {d : Nat} {L : List (Box d)}

def good (L : List (Box d)) (c : Window d) (i : Fin d) :=
  if axis c i = none then 0
  else if (units L (put c i none)).length = 0 then
    if (edges L (put c i none) i).length = 3 then 1 else 0
  else 0

def goodN (L : List (Box d)) (c : Window d) := sumI (good L c)

theorem edge_pair (L : List (Box d)) (c : Window d) (i : Fin d) :
    ∀ b ∈ edges L c i, isPair (axis b i) = 1 := by
  intro b hb
  exact (of_decide_eq_true (List.mem_filter.mp hb).2).2

theorem even_degrees (h : Double L) (c : Window d) (hz : units L c = [])
    (i : Fin d) (hi : axis c i = none) (v : Fin 3) : (sliceEdges (edges L c i) i v).length % 2 = 0 := by
  rw [← child_edges L c hz i hi v]
  exact even_units h _

theorem child_good (L : List (Box d)) (c : Window d) (i : Fin d)
    (hi : axis c i = none) (v : Fin 3) :
    good L (child c i v) i =
      if (units L c).length = 0 then (if (edges L c i).length = 3 then 1 else 0) else 0 := by
  simp only [good, child_axis, undo_child c i v hi, Option.some_ne_none, ite_false]

private theorem restored (c : Window d) (i : Fin d) (v : Fin 3) (hv : axis c i = some v) :
    axis (put c i none) i = none ∧ child (put c i none) i v = c := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hv
    refine Fin.cases ?_ (fun j => ?_) i <;> intro h
    · constructor
      · rfl
      · change (some v,c.2) = c
        change c.1 = some v at h
        rw [← h]; rfl
    · have e := ih c.2 j h
      exact ⟨e.1, congrArg (fun t : Window n => (c.1,t)) e.2⟩

theorem good_le (h : Double L) (c : Window d) :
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

private theorem prod_at_le (U : List (Box d)) (i : Fin d) (b : Box d) (hb : b ∈ U) :
    prodAt U i ≤ isPair (axis b i) := by
  match U with
  | [x,y] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    have he (a c : Side) : diff a c ≤ isPair a ∧ diff a c ≤ isPair c := by
      cases a <;> cases c <;> simp [diff, isPair] <;> split <;> omega
    rcases hb with rfl|rfl
    · exact (he _ _).1
    · exact (he _ _).2
  | [] | [_] | _::_::_::_ => exact Nat.zero_le _

theorem prod_le (U : List (Box d)) {b : Box d} (hb : b ∈ U) : prodN U ≤ pairs b := by
  rw [← sumI_pairs]
  exact sumI_mono fun i => prod_at_le U i b hb

def transfer (L : List (Box d)) (i : Fin d) (c : Window d) :=
  pay (units L c) i (good L c i)

def outgoing (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => transfer L i (child c i v)) else 0

def bill (L : List (Box d)) (c : Window d) := sumI (fun i => transfer L i c)

theorem collect (h : Double L) (c : Window d) :
    18 ≤ 9*(units L c).length + sumI (fun i => outgoing L i c) := by
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho⟩ := odd_dir h c hz
    have ht : 18 ≤ outgoing L i c := by
      simp only [outgoing, hi, ite_true, transfer, child_good L c i hi,
        child_edges L c hz i hi, hz, List.length_nil]
      exact pay_bound _ _ (edge_pair L c i) (even_degrees h c hz i hi) ho
    exact Nat.le_trans (Nat.le_trans ht (sumI_ge (fun i => outgoing L i c) i)) (Nat.le_add_left _ _)
  · have he := even_units h c
    have := List.length_pos_iff.mpr hz
    omega

variable (P Q : Nat)

theorem endpoint_mass (h : Double L) :
    18*Q*(P+3*Q)^d ≤ 9*Q*census P Q (fun c => (units L c).length) +
      P*census P Q (bill L) := by
  have hj (i : Fin d) : Q*census P Q (outgoing L i) ≤ P*census P Q (transfer L i) := by
    unfold outgoing
    rw [transport]
    apply Nat.mul_le_mul_left
    apply census_mono
    intro c
    split <;> omega
  have hh := sumI_mono hj
  rw [sumI_mul, sumI_mul, ← census_sumI P Q (outgoing L),
    ← census_sumI P Q (transfer L)] at hh
  have hu := census_mono P Q (collect h)
  rw [census_const, census_add, census_mul] at hu
  have hm := Nat.mul_le_mul_left Q hu
  unfold bill
  rw [Nat.mul_add] at hm
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hm
  grind

theorem compare_line (h : Double L) (i : Fin d) (c : Window d) (hi : axis c i = none) :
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

theorem compare_all (h : Double L) :
    census P Q (fun c => goodN L c * (3*(units L c).length * prodN (units L c))) ≤
    census P Q (fun c => goodN L c * incident (units L c)) := by
  have hh (i : Fin d) :
      census P Q (fun c => good L c i * (3*(units L c).length * prodN (units L c))) ≤
      census P Q (fun c => good L c i * incident (units L c)) := by
    apply grouped P Q i
    · intro c hc
      simp [good,hc]
    · exact compare_line h i
  have mulR (f : Fin d → Nat) (r : Nat) : sumI (fun i => f i * r) = sumI f * r := by
    simpa only [Nat.mul_comm r] using sumI_mul r f
  have hk := sumI_mono hh
  rw [← census_sumI, ← census_sumI] at hk
  simp only [mulR] at hk
  exact hk

end Ternary.Chart
