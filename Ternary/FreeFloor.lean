import Ternary.DualFloor
import Ternary.JointNine
import Ternary.SparseAxes

/-! A graph-free floor from the first three ranks of actual boxes. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart Joint
variable {d : Nat} {L : List (Box d)}

def rate (b : Box d) := 3 - pairs b

private theorem odd (d : Nat) : 3^d % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem top (h : Double L) : 6 ≤ 3*C L 0 + 2*C L 1 := by
  obtain ⟨m,hm⟩ := volume_low h
  have := odd d
  by_cases a : C L 0=0
  · have b : C L 1 % 2 = 1 := by omega
    rw [←sum_Xi] at b
    obtain ⟨i,t⟩ := find_odd _ b
    have := Xi_no_one h a i
    have q := sumI_ge (Xi L) i
    rw [sum_Xi] at q
    omega
  omega

private def load (L : List (Box d)) (i : Fin d) :=
  total L (fun x => if pairs x ≤ 2 then isPair (axis x i) else 0)

private theorem all_load (L : List (Box d)) : sumI (load L) = C L 1 + 2*C L 2 := by
  unfold load C
  rw [sumI_swap,←total_scale,←total_plus]
  apply congrArg (total L)
  funext x
  by_cases t : pairs x ≤ 2
  · simp only [t,ite_true,sumI_pairs]; split <;> split <;> omega
  simp [t,sumI_zero,show pairs x ≠ 1 by omega,show pairs x ≠ 2 by omega]

private theorem axis_price {L : List (Box (d+1))} (h : Double L) (i : Fin (d+1)) :
    18 ≤ 3*C L 0 + 2*C L 1 + 4*load L i := by
  have row : 18 ≤ 3*sum3 (fun v => C (restrictList L i v) 0) +
      2*sum3 (fun v => C (restrictList L i v) 1) := by
    have := top (restrict_double h i 0)
    have := top (restrict_double h i 1)
    have := top (restrict_double h i 2)
    simp only [sum3]; omega
  rw [per_axis,per_axis] at row
  apply Nat.le_trans row
  unfold C load
  simp only [←total_scale,←total_plus]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  cases axis x i with
  | one v =>
    by_cases a : pairs (shrink x i)=0
    · simp [isPair,a]
    by_cases b : pairs (shrink x i)=1
    · simp [isPair,b]
    simp [isPair,a,b]
  | omitOne v =>
    by_cases a : pairs (shrink x i)=0
    · simp [isPair,a]
    by_cases b : pairs (shrink x i)=1
    · simp [isPair,b]
    simp [isPair,a,b]

private theorem ones (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,ih]; omega

private theorem average_price {L : List (Box (d+1))} (h : Double L) (nd : 9 ≤ d+1) :
    162 ≤ 27*C L 0 + 22*C L 1 + 8*C L 2 := by
  by_cases t : 18 ≤ 3*C L 0 + 2*C L 1
  · omega
  let gap := 18-(3*C L 0 + 2*C L 1)
  have e := sumI_mono (fun i => show gap * 1 ≤ 4*load L i by
    have := axis_price h i; unfold gap; omega)
  rw [sumI_mul,ones,sumI_mul,all_load] at e
  have u := Nat.mul_le_mul_left gap nd
  unfold gap at *
  omega

private theorem three {L : List (Box (d+1))} (h : Double L) (ha : C L 0 = 2)
    {i : Fin (d+1)} (hi : Xi L i = 0) : ∃ j, 3 ≤ load L j := by
  have s := together L i (Joint.zero d)
  simp only [zero_eq,freq_zero,freq_one,ha,hi,sum3] at s
  obtain ⟨v,hv⟩ : ∃ v, C (restrictList L i v) 0=0 := by
    apply Classical.byContradiction; intro p
    have n (v) : C (restrictList L i v) 0≠0 := fun b => p ⟨v,b⟩
    have := n 0; have := n 1; have := n 2
    omega
  have c := restrict_double h i v
  obtain ⟨m,hm⟩ := volume_low c
  have odd1 : sumI (fun j => Y L i j v) % 2 = 1 := by
    rw [sumY]; have := odd d; omega
  obtain ⟨j,hj⟩ := find_odd _ odd1
  have ne : i ≠ j := by intro e; subst j; simp [Y,total_const] at hj
  obtain ⟨k,hk⟩ := two_cut L i j ne v
  have : Y L i j v ≠ 1 := by rw [hk]; exact Xi_no_one c hv k
  have m := Y_cap L i j ne v
  refine ⟨j,Nat.le_trans (show 3 ≤ Xi L j + Xij L i j by omega) ?_⟩
  unfold Xi Xij load
  rw [ite_eq_right ne,←total_plus]
  apply total_le
  intro x _
  cases axis x i <;> simp [isPair] <;> (repeat' first | omega | split)

theorem two_four_bound {L : List (Box (d+1))} (h : Double L)
    (ha : C L 0 = 2) (hb : C L 1 = 4) (hd : 5 ≤ d+1) :
    d+1 ≤ 2 + 2*C L 2 := by
  obtain ⟨i,hi⟩ : ∃ i, Xi L i=0 := by
    apply Classical.byContradiction; intro t
    have u := sumI_mono (fun i => show 1 ≤ Xi L i by
      have : Xi L i ≠ 0 := fun b => t ⟨i,b⟩
      omega)
    rw [ones,sum_Xi] at u; omega
  obtain ⟨j,hj⟩ := three h ha hi
  have e := sumI_mono (fun k => show 1 + 2*(if k=j then 1 else 0) ≤ load L k by
    by_cases r : k=j
    · simpa [r] using hj
    have := axis_price h k
    rw [ite_eq_right r]; omega)
  rw [sumI_add,ones,sumI_mul,sumI_delta,all_load] at e
  omega

theorem minimum (cov : Double L) (nd : 9 ≤ d) : 18 ≤ total L rate := by
  have eq : total L rate = 3*C L 0 + 2*C L 1 + C L 2 := by
    unfold C rate
    rw [←total_scale,←total_scale,←total_plus,←total_plus]
    apply congrArg (total L)
    funext x; split <;> split <;> split <;> omega
  rw [eq]
  cases d with
  | zero => contradiction
  | succ d =>
    have av := average_price cov nd
    obtain ⟨m,hm⟩ := volume_low cov
    have := odd (d+1)
    by_cases a : C L 0=0
    · obtain ⟨u,v⟩ := sparse_axes cov a
      by_cases b : C L 1=5
      · have := u b; omega
      by_cases c : C L 1=7
      · have := v c; omega
      omega
    by_cases t : C L 0=2 ∧ C L 1=4
    · have := two_four_bound cov t.1 t.2 (by omega); omega
    have y : C L 0=2 ∨ C L 0=4 ∨ 6 ≤ C L 0 := by omega
    rcases y with y|y|y
    · have : C L 1≤2 ∨ C L 1=4 ∨ 6 ≤ C L 1 := by omega
      rcases this with e|e|e <;> omega
    · have : C L 1=1 ∨ 3 ≤ C L 1 := by omega
      omega
    omega

end Ternary.Active.Refine.Foot.Offset.Free
