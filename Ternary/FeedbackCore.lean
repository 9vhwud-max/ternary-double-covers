import Ternary.WeightedRivals

/-! Nonuniform weights force several separate branching vertices within
one component. A single highly branching row is not enough. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d} {c : Window d}

theorem rival_component (hi : serves L i c) (j : Fin d) :
    rival L i c j + vote L c j ≤ component L i j := by
  classical
  have link {x : Window d} (a : serves L i x) (b : serves L j x) :
      Path L i j ∧ Path L j i :=
    same_component (Nat.le_antisymm (a.1.2 _ b.1.1) (b.1.2 _ a.1.1))
  by_cases h : serves L j c
  · have ne : field L j c % 2 ≠ 0 := by rw [h.1.1]; decide
    simp [vote,h,rival,ne,component,link hi h]
  simp only [vote,ite_eq_right h,Nat.add_zero]
  unfold rival
  split
  · next e =>
    obtain ⟨_,_,u,hu⟩ := e
    simp [component,link (keep hi u) hu]
  · exact Nat.zero_le _

theorem joint_count (hi : serves L i c) :
    sumI (rival L i c) + crowd L c ≤ sumI (component L i) := by
  have s := sumI_mono (rival_component hi)
  rw [sumI_add] at s
  exact s

def hub (L : List (Box d)) (i : Fin d) :=
  ∃ z, count L z = 0 ∧ serves L i z ∧ crowd L z = 1 ∧ 3 ≤ sumI (rival L i z)

noncomputable def indicator (L : List (Box d)) (i : Fin d) : Nat := by
  classical
  exact if hub L i then 1 else 0

noncomputable def hubWeight (L : List (Box d)) (i : Fin d) := 2 + indicator L i

noncomputable def hubsAt (L : List (Box d)) (i : Fin d) :=
  sumI (fun j => indicator L j * component L i j)

private theorem item (L : List (Box d)) (j : Fin d) : indicator L j ≤ 1 := by
  unfold indicator; split <;> omega

private theorem high (L : List (Box d)) (i : Fin d) (c : Window d) :
    rivals (hubWeight L) L i c ≤ 3 * sumI (rival L i c) := by
  unfold rivals
  rw [← sumI_mul]
  apply sumI_mono; intro j
  exact Nat.mul_le_mul_right _ (by unfold hubWeight; have := item L j; omega)

private theorem low (L : List (Box d)) (c : Window d) :
    2 * crowd L c ≤ cost (hubWeight L) L c := by
  unfold cost crowd
  rw [← sumI_mul]
  apply sumI_mono; intro j
  exact Nat.mul_le_mul_right _ (by unfold hubWeight; omega)

private theorem core (hi : serves L i c) (hz : count L c = 0)
    (e : 3*cost (hubWeight L) L c < rivals (hubWeight L) L i c)
    (hw : Five L) :
    crowd L c = 1 ∧ sumI (rival L i c) = 4 ∧ hub L i ∧
      2 ≤ sumI (fun j => indicator L j * rival L i c j) ∧
      3 ≤ hubsAt L i ∧ sumI (component L i) = 5 := by
  classical
  have upper := high L i c
  have lower := low L c
  have size := joint_count hi
  have := hw i
  have := crowd_size hw hi
  have one : crowd L c = 1 := by omega
  have hubi : hub L i := ⟨c,hz,hi,one,by omega⟩
  have vi : indicator L i = 1 := ite_eq_left hubi
  have cap := sumI_ge (fun j => hubWeight L j * vote L c j) i
  have thr : 3 ≤ cost (hubWeight L) L c :=
    Nat.le_trans (by simp [hubWeight,vi,vote,hi]) cap
  have split : rivals (hubWeight L) L i c =
      2*sumI (rival L i c) + sumI (fun j => indicator L j * rival L i c j) := by
    simp only [rivals,hubWeight,Nat.add_mul,sumI_add,sumI_mul]
  have pool : sumI (fun j => indicator L j * rival L i c j) +
      sumI (fun j => indicator L j * vote L c j) ≤ hubsAt L i := by
    rw [← sumI_add]; apply sumI_mono; intro j
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (rival_component hi j)
  have plus : 1 ≤ sumI (fun j => indicator L j * vote L c j) :=
    Nat.le_trans (by simp [vi,vote,hi]) (sumI_ge (fun j => indicator L j * vote L c j) i)
  exact ⟨one,by omega,hubi,by omega,by omega,by omega⟩

/-- At least two of the four rivals must in turn branch at singleton
holes, in the same five-vertex component. -/
theorem feedback_core (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ c i, count L c = 0 ∧ serves L i c ∧ crowd L c = 1 ∧
      sumI (rival L i c) = 4 ∧ hub L i ∧
      2 ≤ sumI (fun j => indicator L j * rival L i c j) ∧
      3 ≤ hubsAt L i ∧ sumI (component L i) = 5 := by
  apply Classical.byContradiction; intro no
  apply Nat.not_le_of_lt small
  apply axis_threshold (hubWeight L) h (by intro; unfold hubWeight; omega)
  intro c i hz hi
  exact Nat.le_of_not_lt fun e => no ⟨c,i,hz,hi,core hi hz e w⟩

theorem two_hubs (h : Double L) (w : Five L)
    (hs : ∀ i, sumI (component L i) = 5 → hubsAt L i ≤ 2) : 2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro small
  obtain ⟨_,i,_,_,_,_,_,_,a,b⟩ := feedback_core h w small
  have := hs i b
  omega

/-- A sparse branching criterion without a bound on component sizes.
At most one singleton hub is allowed per large component, and the local
supply of new rivals is limited. Both supply caps hold for size ≤ 7. -/
theorem sparse_threshold (h : Double L)
    (one : ∀ i, 5 ≤ sumI (component L i) → hubsAt L i ≤ 1)
    (limit : ∀ c i, count L c = 0 → serves L i c → 5 ≤ sumI (component L i) →
      sumI (rival L i c) ≤ 6 ∧ (2 ≤ crowd L c → sumI (rival L i c) ≤ 5)) :
    2^d ≤ L.length := by
  classical
  -- Give small components uniform weight by switching off their indicators.
  let H (i : Fin d) := if 5 ≤ sumI (component L i) then indicator L i else 0
  let a (i : Fin d) := 1 + H i
  apply axis_threshold a h (fun _ => by unfold a; omega)
  intro c i z hi
  have cs := joint_count hi
  have live : 1 ≤ crowd L c := Nat.le_trans (by simp [vote,hi]) (sumI_ge (vote L c) i)
  have link {j : Fin d} (hj : rival L i c j = 1) :
      Path L i j ∧ Path L j i := by
    have he := rival_component hi j
    unfold component at he; split at he <;> first | assumption | omega
  have branch : sumI (fun j => H j * rival L i c j) +
        sumI (fun j => H j * vote L c j) ≤ hubsAt L i := by
    rw [←sumI_add]; apply sumI_mono; intro j
    rw [←Nat.mul_add]
    have : H j ≤ indicator L j := by unfold H; split <;> omega
    exact Nat.mul_le_mul this (rival_component hi j)
  have expansion : rivals a L i c = sumI (rival L i c) +
      sumI (fun j => H j * rival L i c j) := by
    simp only [rivals,a,Nat.add_mul,Nat.one_mul,sumI_add]
  have charge : cost a L c = crowd L c + sumI (fun j => H j * vote L c j) := by
    simp only [cost,a,Nat.add_mul,Nat.one_mul,sumI_add,crowd]
  by_cases big : 5 ≤ sumI (component L i)
  · have := one i big
    have := limit c i z hi big
    by_cases wide : 2 ≤ crowd L c
    · omega
    by_cases strong : 3 ≤ sumI (rival L i c)
    · have hh : hub L i := ⟨c,z,hi,by omega,strong⟩
      have pos : 1 ≤ sumI (fun j => H j * vote L c j) :=
        Nat.le_trans (by simp [H,big,indicator,hh,vote,hi])
          (sumI_ge (fun j => H j * vote L c j) i)
      omega
    omega
  have trans {u v x : Fin d} (p : Path L u v) (q : Path L v x) : Path L u x := by
    induction q with
    | nil => exact p
    | step _ e ih => exact .step ih e
  have off (j : Fin d) : H j * rival L i c j = 0 := by
    by_cases e : rival L i c j = 1
    · obtain ⟨p,q⟩ := link e
      have s : sumI (component L j) ≤ sumI (component L i) := by
        apply sumI_mono; intro k
        by_cases h : Path L j k ∧ Path L k j
        · simp [component,h,trans p h.1,trans h.2 q]
        simp [component,h]
      simp [H,show ¬ 5 ≤ sumI (component L j) by omega]
    have zero : rival L i c j = 0 := by unfold rival at *; split <;> grind
    simp [zero]
  rw [funext off,sumI_zero] at expansion
  omega

theorem seven_components (h : Double L) (w : ∀ i, sumI (component L i) ≤ 7)
    (one : ∀ i, 5 ≤ sumI (component L i) → hubsAt L i ≤ 1) : 2^d ≤ L.length := by
  apply sparse_threshold h one
  intro c i _ hi _
  have := joint_count hi
  have := w i
  have : 1 ≤ crowd L c := Nat.le_trans (by simp [vote,hi]) (sumI_ge (vote L c) i)
  omega

end Ternary.Active.Refine
