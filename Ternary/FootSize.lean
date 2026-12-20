import Ternary.FootSizePair
import Ternary.FootSizeTable

/-! A lower bound on the size of a deficient family with one chosen line
at every zero. It need not be minimal, connected or closed. -/
namespace Ternary.Active.Refine.Foot
open Lower hiding slice
open SmallGrid Chart
variable {d : Nat} {L : List (Box d)} {P K : Window d → Nat}
    {M : Fin d → Window d → Nat}

theorem least (M : Fin d → Window d → Nat) (pos : 0 < amount M) :
    ∃ i, 0 < census 1 1 (M i) ∧
      ∀ j, 0 < census 1 1 (M j) → census 1 1 (M i) ≤ census 1 1 (M j) := by
  let g := fun i => census 1 1 (M i)
  obtain ⟨i,hi⟩ : ∃ i, 0 < g i := by
    apply Classical.byContradiction
    intro no
    have z : g = fun _ => 0 := by
      funext i; exact Nat.eq_zero_of_not_pos (fun lt => no ⟨i,lt⟩)
    rw [amount_sum] at pos
    change 0 < sumI g at pos
    rw [z,sumI_zero] at pos
    contradiction
  suffices ∀ n, (∃ t, 0 < g t ∧ g t = n) →
      ∃ i, 0 < g i ∧ ∀ j, 0 < g j → g i ≤ g j from this _ ⟨i,hi,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨a,ha,ea⟩
    by_cases e : ∃ j, 0 < g j ∧ g j < n
    · obtain ⟨j,hj,l⟩ := e
      exact ih (g j) l ⟨j,hj,rfl⟩
    exact ⟨a,ha,fun j hj => Nat.le_of_not_lt fun l => e ⟨j,hj,by omega⟩⟩

theorem many_directions (h : Double L) (g : Grid L P M)
    (loss : census 1 1 P/3 < amount M) :
    4*amount M ≤ census 1 1 P * sumI (live M) := by
  let n := census 1 1 P
  let m (i) := census 1 1 (M i)
  by_cases he : ∃ i, n < 4*m i
  · obtain ⟨i,hi⟩ := he
    have cap : 3*m i ≤ n := line_mass g.marks i
    change n/3 < amount M at loss
    obtain ⟨j,ne,pj⟩ : ∃ j, i≠j ∧ 0<m j := by
      apply Classical.byContradiction
      intro no
      have single (t) : m t ≤ m i*(if t=i then 1 else 0) := by
        by_cases ti : t=i
        · simp [ti]
        have : m t=0 := Nat.eq_zero_of_not_pos (fun p => no ⟨t,Ne.symm ti,p⟩)
        omega
      have hs := sumI_mono single
      rw [sumI_mul,sumI_delta,Nat.mul_one] at hs
      have ee : amount M = sumI m := amount_sum M
      omega
    let e := 4*m i-n
    have each (t) : 4*m t + e*(if t=j then 1 else 0) ≤
        n*live M t + e*(if t=i then 1 else 0) := by
      change 4*m t + _ ≤ n*(if m t=0 then 0 else 1) + _
      by_cases ti : t=i
      · subst t
        simp only [ite_eq_right ne,ite_eq_right (by omega : m i≠0),ite_true,
          Nat.mul_one,Nat.mul_zero,e]
        omega
      have pp : 2*(m i+m t) ≤ n := g.pair_limit h (Ne.symm ti)
      by_cases tj : t=j
      · subst t
        simp only [ite_eq_right ti,ite_eq_right (Nat.ne_of_gt pj),ite_true,
          Nat.mul_one,Nat.mul_zero,e]
        omega
      rw [ite_eq_right ti,ite_eq_right tj,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
      split <;> omega
    have s := sumI_mono each
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_mul,sumI_delta,sumI_delta] at s
    have eq : amount M=sumI m := amount_sum M
    change 4*amount M ≤ n*sumI (live M)
    omega
  have each (i) : 4*m i ≤ n*live M i := by
    have l : 4*m i ≤ n := Nat.le_of_not_lt (fun gt => he ⟨i,gt⟩)
    change 4*m i ≤ n*(if m i=0 then 0 else 1)
    split <;> omega
  have s := sumI_mono each
  rw [sumI_mul,sumI_mul] at s
  rw [amount_sum]; exact s

private theorem light (h : Double L) (g : Grid L P M) (small : census 1 1 P≤85)
    (loss : price (census 1 1 P) < amount M) :
    ∃ i, 0 < census 1 1 (M i) ∧
      ((4*price (census 1 1 P)+3)/census 1 1 P+1)*census 1 1 (M i) ≤ amount M ∧
      4*census 1 1 (M i) ≤ census 1 1 P := by
  obtain ⟨i,hi,lo⟩ := least M (by omega)
  let n := census 1 1 P
  have m : 3*census 1 1 (M i) ≤ n := line_mass g.marks i
  have row (j) : census 1 1 (M i)*live M j ≤ census 1 1 (M j) := by
    by_cases e : 0 < census 1 1 (M j)
    · rw [live,ite_eq_right (Nat.ne_of_gt e),Nat.mul_one]
      exact lo j e
    rw [live,ite_eq_left (Nat.eq_zero_of_not_pos e),Nat.mul_zero]
    omega
  have lower := sumI_mono row
  rw [sumI_mul,←amount_sum] at lower
  have upper : 4*amount M ≤ n*sumI (live M) :=
    many_directions h g (Nat.lt_of_le_of_lt (value small).2.1 loss)
  change price n < amount M at loss
  have num : (4*price n+3)/n + 1 ≤ sumI (live M) := by
    apply Nat.le_of_not_lt
    intro e
    have eq := Nat.mul_le_mul_left n (by omega : sumI (live M) ≤ (4*price n+3)/n)
    have zz := Nat.mul_div_le (4*price n+3) n
    omega
  refine ⟨i,hi,?_,?_⟩
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ num) lower
  apply Nat.le_of_mul_le_mul_right _ (show 0 < sumI (live M) from Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) num)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 lower) upper

theorem grid_capacity (h : Double L) (g : Grid L P M) (small : census 1 1 P ≤ 85) :
    amount M ≤ price (census 1 1 P) := by
  suffices ∀ n, n≤85 → ∀ (Q : Window d → Nat) (R : Fin d → Window d → Nat),
      Grid L Q R → census 1 1 Q=n → amount R ≤ price n from this _ small P M g rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro sz Q R gr mass
    apply Nat.le_of_not_lt
    intro loss
    rw [←mass] at loss
    obtain ⟨i,pos,lo,cut⟩ := light h gr (by omega) loss
    let p (u) := census 1 1 (slice Q i u)
    let m (u) := amount (sectionM R i u)
    obtain ⟨a,b,c,v,ab,bc,cv,perm⟩ := descending p
    have et : p a+p b+p c+p v = census 1 1 Q :=
      (perm p).trans (split_sum Q i).symm
    have em : amount R = m a+m b+m c+m v+census 1 1 (R i) := by
      rw [split_amount R i,←perm m]
    have cx : 2*census 1 1 (R i) ≤ p b+p c+p v ∧
        census 1 1 (R i) ≤ p c+p v := axis_caps gr.marks gr.bin i perm
    have sub (u) (lt : p u<n) : m u ≤ price (p u) :=
      ih _ lt (by omega) _ _ (gr.restrict i u) rfl
    have sa := sub a (by omega)
    have sb := sub b (by omega)
    have sc := sub c (by omega)
    have sv := sub v (by omega)
    exact Nat.not_le_of_lt loss (prices ab bc cv et (by omega) cut cx.1 cx.2 pos (by omega) lo)

theorem core_size (h : Double L) (r : Runs L K M) (loss : Deficient L K) :
    86 ≤ subtotal K (occupied L) ∧ 87 ≤ subtotal K (emptyAt L) ∧
      173 ≤ census 1 1 K := by
  have e : amount M = subtotal K (emptyAt L) := by
    unfold amount subtotal; simp only [r.mark]
  unfold Deficient at loss
  have m := local_mass h K
  by_cases small : subtotal K (occupied L) ≤ 85
  · have a : amount M ≤ subtotal K (occupied L) :=
      Nat.le_trans (grid_capacity h (r.grid h) small) (value small).1
    omega
  omega

theorem closed_size (h : Double L) (bin : ∀ c, K c ≤ 1) (cl : ClosedOn L K)
    (loss : Deficient L K) :
    86 ≤ subtotal K (occupied L) ∧ 87 ≤ subtotal K (emptyAt L) ∧
      173 ≤ census 1 1 K := by
  obtain ⟨J,F,below,r,e,_⟩ := prune h bin cl loss
  obtain ⟨p,z,m⟩ := core_size h r e
  exact ⟨Nat.le_trans p (census_mono 1 1 (fun c => Nat.mul_le_mul_right _ (below c))),
    Nat.le_trans z (census_mono 1 1 (fun c => Nat.mul_le_mul_right _ (below c))),
    Nat.le_trans m (census_mono 1 1 below)⟩

end Ternary.Active.Refine.Foot
