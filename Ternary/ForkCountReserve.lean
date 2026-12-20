import Ternary.ForkCount

/-! Tied directions impose cut-independent costs with a discount
only when the deleted axis itself belongs to the tie. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer Adapt
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {x : Window d}

noncomputable def deg (L : List (Box d)) := degree L (fun _ => True)

noncomputable def tie (L : List (Box d)) (x : Window d) :=
  if count L x = 0 ∧ 2 ≤ deg L x then 15 * deg L x else 0

noncomputable def fee (L : List (Box d)) (x : Window d) :=
  if count L x = 0 ∧ 2 ≤ deg L x then (if deg L x = 2 then 30 else 15) else 0

noncomputable def rebate (L : List (Box d)) (i : Fin d) (x : Window d) :=
  fee L x * bit L (fun _ => True) x i

noncomputable def drop (A : Fin d → Prop) (i : Fin d) := if A i then 0 else 1

private theorem holds {i : Fin d} (p : Live L (fun _ => True) i x) (a : A i) :
    Live L A i x :=
  ⟨⟨a,p.1.2.1,fun j _ => p.1.2.2 j trivial⟩,p.2⟩

private theorem survives (c : Cut41 L A) (x : Window d) :
    let lost := sumI (fun i => drop A i * bit L (fun _ => True) x i)
    lost ≤ 1 ∧ deg L x ≤ degree L A x + lost := by
  intro lost
  have row (i) :
      drop A i * bit L (fun _ => True) x i ≤ bit L (fun j => ¬ A j) x i ∧
      bit L (fun _ => True) x i ≤ bit L A x i + drop A i * bit L (fun _ => True) x i := by
    by_cases p : Live L (fun _ => True) i x
    · by_cases a : A i
      · simp [bit,p,a,drop,holds p a]
      simp [bit,p,a,drop,holds (A:=fun j => ¬ A j) p a]
    simp [bit,p]
  have s := sumI_mono fun i => (row i).2
  rw [sumI_add] at s
  refine ⟨Nat.le_trans (sumI_mono fun i => (row i).1) ?_,s⟩
  change degree L (fun j => ¬ A j) x ≤ 1
  by_cases z : degree L (fun j => ¬ A j) x = 0
  · omega
  obtain ⟨i,p⟩ := some_live z
  exact Nat.le_trans (bounds p).2 (c.2 i p.1.1)

theorem preserve_credit (cov : Double L) (c : Cut41 L A) (x : Window d) :
    cash L x + tie L x + load (ticket L A) x * clip L A x ≤
      bank L A x + sumI (fun i => drop A i * rebate L i x) := by
  have u := cash_price cov c x
  have r : sumI (fun i => drop A i * rebate L i x) =
      fee L x * sumI (fun i => drop A i * bit L (fun _ => True) x i) := by
    simp only [rebate,Nat.mul_left_comm (drop A _) (fee L x),sumI_mul]
  rw [r]
  by_cases z : count L x = 0 ∧ 2 ≤ deg L x
  · have cash0 : cash L x = 0 := by unfold cash; rw [z.1]; split <;> decide
    rw [tie,ite_eq_left z,fee,ite_eq_left z,cash0]
    obtain ⟨a,b⟩ := survives c x
    have lo : 2 ≤ deg L x := z.2
    have non : degree L A x ≠ 0 := by omega
    obtain ⟨i,p⟩ := some_live non
    rw [unclaimed_hole cov z.1 (here p),Nat.zero_mul]
    have t : 2 ≤ degree L A x → 15 * degree L A x ≤ bank L A x :=
      fun h => Nat.le_trans (tied_bonus cov c.1 z.1 h) (Nat.le_add_left _ _)
    split <;> omega
  rw [tie,ite_eq_right z,fee,ite_eq_right z]
  omega

noncomputable def reserveTotal (L : List (Box d)) :=
  census 1 1 (cash L) + census 1 1 (tie L)

theorem per_cut (cov : Double L) (c : Cut41 L A) :
    60 * 4^d + reserveTotal L ≤ 60 * (2^d * L.length) +
      60 * census 1 1 (stuck L A) + sumI (fun i => drop A i * census 1 1 (rebate L i)) := by
  have t := census_mono 1 1 (preserve_credit cov c)
  simp only [census_add, census_sumI 1 1 (fun i y => drop A i * rebate L i y),
    census_mul] at t
  have b := census_mono 1 1 (clipped L A)
  rw [census_add,census_mul,census_mul,exchange,subtotal] at b
  have := base cov c.1
  unfold reserveTotal
  omega

/-- A hole is counted only once for a fixed axis, even if it
issues a blocked ticket under many simultaneous deletions. -/
def Witness (L : List (Box d)) (i : Fin d) (x : Window d) :=
  ∃ A, Cut41 L A ∧ stuck L A x ≠ 0 ∧ ticket L A i x = 1

noncomputable def flag (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Witness L i x then 1 else 0

noncomputable def rows (L : List (Box d)) (i : Fin d) := census 1 1 (flag L i)

noncomputable def score (L : List (Box d)) (i : Fin d) :=
  60 * rows L i + census 1 1 (rebate L i)

theorem cut_score (cov : Double L) (c : Cut41 L A) :
    60 * 4^d + reserveTotal L ≤ 60 * (2^d * L.length) + sumI (fun i => drop A i * score L i) := by
  have b (x) : stuck L A x ≤ sumI (fun i => drop A i * flag L i x) := by
    by_cases v : stuck L A x = 0
    · rw [v]; exact Nat.zero_le _
    obtain ⟨_,_,i,p,q,_⟩ := blocked cov v
    apply Nat.le_trans _ (sumI_ge _ i)
    rw [drop,ite_eq_right p.1,flag,ite_eq_left (show Witness L i x from ⟨A,c,v,q⟩)]
    unfold stuck; split <;> decide
  have y := census_mono 1 1 b
  rw [census_sumI 1 1 (fun i x => drop A i * flag L i x)] at y
  simp only [census_mul] at y
  have := per_cut cov c
  simp only [score,rows,Nat.mul_add,Nat.mul_left_comm (drop A _) 60,sumI_add,sumI_mul]
  omega

noncomputable def safeTie (L : List (Box d)) (x : Window d) := tie L x - fee L x

noncomputable def safeReserve (L : List (Box d)) :=
  census 1 1 (cash L) + census 1 1 (safeTie L)

theorem cut_rows (cov : Double L) (c : Cut41 L A) :
    60 * 4^d + safeReserve L ≤
      60 * (2^d * L.length) + 60 * sumI (fun i => drop A i * rows L i) := by
  have t (x) : safeTie L x + sumI (fun i => drop A i * rebate L i x) ≤ tie L x := by
    have eq : sumI (fun i => drop A i * rebate L i x) =
        fee L x * sumI (fun i => drop A i * bit L (fun _ => True) x i) := by
      simp only [rebate,Nat.mul_left_comm (drop A _) (fee L x),sumI_mul]
    rw [eq]
    have a := Nat.mul_le_mul_left (fee L x) (survives c x).1
    rw [Nat.mul_one] at a
    have f : fee L x ≤ tie L x := by unfold fee tie; split <;> first | split <;> omega | omega
    unfold safeTie; omega
  have b := census_mono 1 1 t
  simp only [census_add, census_sumI 1 1 (fun i y => drop A i * rebate L i y),
    census_mul] at b
  have := cut_score cov c
  simp only [score,Nat.mul_add,Nat.mul_left_comm (drop A _) 60,sumI_add,sumI_mul,
    reserveTotal] at this
  unfold safeReserve; omega

end Ternary.Active.Refine.Cascade.ForkCount
