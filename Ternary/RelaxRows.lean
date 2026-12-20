import Ternary.RelaxGate

/-! The first active rank partitions the holes. Distinct active ranks
give a 38-unit price, two active axes at the same rank give 36,
and a lone odd axis still gives 18. -/
namespace Ternary.Active.Refine.Cascade.Relax
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {r : Nat} {i : Fin d} {x : Window d}

def Two (L : List (Box d)) (x : Window d) :=
  ∃ i j, field L i x % 2 = 1 ∧ field L j x % 2 = 1 ∧ i ≠ j

def Different (L : List (Box d)) (x : Window d) :=
  ∃ i j, field L i x % 2 = 1 ∧ field L j x % 2 = 1 ∧ rank L i ≠ rank L j

noncomputable def demand (L : List (Box d)) (x : Window d) :=
  if Different L x then 38 else if Two L x then 36 else 18

noncomputable def slot (L : List (Box d)) (r : Nat) (i : Fin d) := if rank L i = r then 1 else 0

theorem slot_bound (w : Five L) (e : rank L i = r) :
    1 ≤ sumI (slot L r) ∧ sumI (slot L r) ≤ 5 := by
  refine ⟨Nat.le_trans (by simp [slot,e]) (sumI_ge (slot L r) i),?_⟩
  apply Nat.le_trans _ (w i)
  apply sumI_mono
  intro j
  unfold slot; split
  · rename_i f
    simp [component,same_component (e.trans f.symm)]
  exact Nat.zero_le _

theorem enough (w : Five L) (f : Front L r x) :
    sumI (slot L r) * demand L x ≤ 5 * sumI (ask L r x) := by
  obtain ⟨i,e,p⟩ := f
  have sz := slot_bound w e
  by_cases l : Later L r x
  · obtain ⟨j,t,o⟩ := l
    have mixed : Different L x := ⟨i,j,p.2.1,o,by omega⟩
    have a (k) : 5 * slot L r k + 13 * (if k=i then 1 else 0) ≤ ask L r x k := by
      have late : Later L r x := ⟨j,t,o⟩
      by_cases b : k=i
      · subst k; simp [slot,ask,e,p.2.1]
      simp only [slot,ask,b,ite_false,late,ite_true]; split <;> simp <;> split <;> decide
    have b := sumI_mono a
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta] at b
    rw [demand,ite_eq_left mixed]; omega
  have rank_eq (k) (o : field L k x % 2 = 1) : rank L k = r := by
    have low := p.2.2 k trivial o
    have up : ¬r < rank L k := fun t => l ⟨k,t,o⟩
    omega
  have same : ¬Different L x := by
    rintro ⟨j,k,a,b,c⟩
    exact c ((rank_eq j a).trans (rank_eq k b).symm)
  rw [demand,ite_eq_right same]
  split
  · rename_i b
    obtain ⟨j,k,a,b,c⟩ := b
    have t (m) : 18 * (if m=j then 1 else 0) + 18 * (if m=k then 1 else 0) ≤ ask L r x m := by
      by_cases u : m=j
      · subst m; simp [ask,a,c,rank_eq j a]
      by_cases v : m=k
      · subst m; simp [ask,b,u,rank_eq k b]
      simp [u,v]
    have y := sumI_mono t
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta] at y
    omega
  have b := sumI_ge (ask L r x) i
  rw [show ask L r x i = 18 by simp [ask,e,p.2.1]] at b
  omega

theorem row (cov : Double L) (w : Five L) (s : Through L K) (r : Nat) :
    subtotal (sector L K r) (fun x => emptyAt L x * demand L x) ≤
      30 * subtotal (sector L K r) (occupied L) := by
  by_cases e : ∃ i, rank L i = r
  · obtain ⟨i,e⟩ := e
    have sz := slot_bound w e
    let M := sumI (slot L r)
    let U := sector L K r
    let F (j) (x) := U x * (emptyAt L x * ask L r x j)
    have pay := sumI_mono (direction cov w (above s r))
    change sumI (fun j => census 1 1 (F j)) ≤
      sumI (fun j => slot L r j * (6 * subtotal U (occupied L))) at pay
    rw [←census_sumI 1 1 F] at pay
    simp only [Nat.mul_comm (slot L r _),sumI_mul] at pay
    have cost (x) : M * (U x * (emptyAt L x * demand L x)) ≤
        5 * sumI (fun j => F j x) := by
      by_cases f : Front L r x
      · have a := Nat.mul_le_mul_left (U x * emptyAt L x) (enough w f)
        simp only [F,sumI_mul]
        simpa only [M,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using a
      simp [U,sector,f]
    have z := census_mono 1 1 cost
    rw [census_mul,census_mul] at z
    have a := Nat.le_trans z (Nat.mul_le_mul_left 5 pay)
    apply Nat.le_of_mul_le_mul_left _ sz.1
    change M * census 1 1 _ ≤ M * (30 * subtotal U (occupied L))
    refine Nat.le_trans a (Nat.le_of_eq ?_)
    unfold M; rw [show 30 = 5*6 by decide]; ac_rfl
  have no (x) : ¬Front L r x := by rintro ⟨i,h,_⟩; exact e ⟨i,h⟩
  simp [subtotal,sector,no,census_const]

private noncomputable def height (L : List (Box d)) := sumI (rank L)+1

private theorem scan (K : Window d → Nat) (x : Window d) :
    sumI (fun j : Fin (height L) => sector L K j.val x) ≤ K x ∧
    ((∃ i, field L i x % 2 = 1) →
      sumI (fun j : Fin (height L) => sector L K j.val x) = K x) := by
  by_cases a : ∃ i, field L i x % 2 = 1
  · obtain ⟨i,o⟩ := a
    obtain ⟨t,p⟩ := locate (L:=L) (A:=fun _ => True) (x:=x) ⟨i,trivial,o⟩
    let k : Fin (height L) := ⟨rank L t,Nat.lt_succ_of_le (sumI_ge (rank L) t)⟩
    have iff (j : Fin (height L)) : Front L j.val x ↔ j=k := by
      constructor
      · rintro ⟨v,e,q⟩
        apply Fin.ext
        rw [←e]
        exact Nat.le_antisymm (q.2.2 _ trivial p.2.1) (p.2.2 _ trivial q.2.1)
      rintro rfl
      exact ⟨t,rfl,p⟩
    have eq (j : Fin (height L)) : sector L K j.val x = K x * (if j=k then 1 else 0) := by
      simp only [sector,iff]; split <;> simp
    rw [funext eq,sumI_mul,sumI_delta,Nat.mul_one]
    simp
  have no (r) : ¬Front L r x := by rintro ⟨i,_,p⟩; exact a ⟨i,p.2.1⟩
  simp [sector,no,a,sumI_zero]

theorem weighted (cov : Double L) (w : Five L) (s : Through L K) :
    subtotal K (fun x => emptyAt L x * demand L x) ≤ 30 * subtotal K (occupied L) := by
  let F (j : Fin (height L)) := sector L K j.val
  let Z (x) := emptyAt L x * demand L x
  have q := sumI_mono (fun j : Fin (height L) => row cov w s j.val)
  unfold subtotal at q ⊢
  rw [sumI_mul,←census_sumI 1 1 (fun j x => F j x * Z x),
    ←census_sumI 1 1 (fun j x => F j x * occupied L x)] at q
  have h (x) : sumI (fun j => F j x * Z x) = K x * Z x := by
    by_cases z : count L x = 0
    · obtain ⟨i,_,o⟩ := starred cov z
      have a : sumI (fun j => F j x) = K x := (scan (L:=L) K x).2 ⟨i,o⟩
      simp only [Nat.mul_comm _ (Z x),sumI_mul,a]
    simp [Z,emptyAt,z,sumI_zero]
  rw [funext h] at q
  apply Nat.le_trans q
  apply Nat.mul_le_mul_left
  apply census_mono
  intro x
  simp only [Nat.mul_comm _ (occupied L x),sumI_mul]
  exact Nat.mul_le_mul_left _ (scan K x).1

end Ternary.Active.Refine.Cascade.Relax
