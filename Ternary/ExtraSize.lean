import Ternary.ExtraSizeMerge
import Ternary.ExtraSizeTable

/-! A lower bound on the size of a deficient family with one chosen line
at every zero. It need not be minimal, connected or closed. -/
namespace Ternary.Active.Refine.Foot.Extra
open Lower hiding slice
open SmallGrid Chart
variable {d : Nat} {L : List (Box d)} {P K : Window d → Nat}
    {M : Fin d → Window d → Nat}

private theorem light (h : Double L) (g : Grid L P M) (small : census 1 1 P≤97)
    (loss : price (census 1 1 P) < amount M) :
    ∃ i, 0 < census 1 1 (M i) ∧
      ((4*price (census 1 1 P)+3)/census 1 1 P+1)*census 1 1 (M i) ≤ amount M ∧
      4*census 1 1 (M i) ≤ census 1 1 P ∧
      census 1 1 (M i) * sumI (live M) ≤ amount M := by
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
  refine ⟨i,hi,?_,?_,lower⟩
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ num) lower
  apply Nat.le_of_mul_le_mul_right _ (show 0 < sumI (live M) from Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) num)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 lower) upper

theorem grid_capacity (h : Double L) (g : Grid L P M) (small : census 1 1 P ≤ 97) :
    amount M ≤ price (census 1 1 P) := by
  suffices ∀ n, n≤97 → ∀ (Q : Window d → Nat) (R : Fin d → Window d → Nat),
      Grid L Q R → census 1 1 Q=n → amount R ≤ price n from this _ small P M g rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro sz Q R gr mass
    apply Nat.le_of_not_lt
    intro loss
    rw [←mass] at loss
    obtain ⟨i,pos,lo,cut,each⟩ := light h gr (by omega) loss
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
    have pc := project gr h i a pos (by omega)
    let t := census 1 1 (R i)
    have num : sumI (live R) - 1 ≤ (amount R - t)/t := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one]
      exact Nat.sub_le_sub_right each _
    have ub := Nat.mul_le_mul_left (p b+p c+p v-2*t) num
    change amount R ≤ m a + t + capacity t +
      (census 1 1 Q - p a - 2*t)*(sumI (live R)-1) at pc
    rw [show census 1 1 Q-p a=p b+p c+p v by omega] at pc
    apply Nat.not_le_of_lt loss
    apply prices ab bc cv et (by omega) cut cx.1 cx.2 pos (by omega) lo
    · unfold t at ub pc; omega
    intro blank sb' sc'
    have raw := project_raw gr i a pos
    change amount R ≤ m a + t + amount (traceM R i a) +
      (census 1 1 Q - p a - 2*t)*(sumI (live R)-1) at raw
    rw [show census 1 1 Q-p a=p b+p c+p v by omega] at raw
    have z : m b + m c + amount (traceM R i a) ≤
        capacity (p b) + capacity (p c) := merge_empty gr h i perm blank sb' sc'
    rw [blank] at sv
    have zero : price 0=0 := by decide +kernel
    unfold t at ub raw
    omega

theorem core_size (h : Double L) (r : Runs L K M) (loss : Deficient L K) :
    98 ≤ subtotal K (occupied L) ∧ 99 ≤ subtotal K (emptyAt L) ∧
      197 ≤ census 1 1 K := by
  have e : amount M = subtotal K (emptyAt L) := by
    unfold amount subtotal; simp only [r.mark]
  unfold Deficient at loss
  have m := local_mass h K
  by_cases small : subtotal K (occupied L) ≤ 97
  · have a : amount M ≤ subtotal K (occupied L) :=
      Nat.le_trans (grid_capacity h (r.grid h) small) (value small).1
    omega
  omega

theorem closed_size (h : Double L) (bin : ∀ c, K c ≤ 1) (cl : ClosedOn L K)
    (loss : Deficient L K) :
    98 ≤ subtotal K (occupied L) ∧ 99 ≤ subtotal K (emptyAt L) ∧
      197 ≤ census 1 1 K := by
  obtain ⟨J,F,below,r,e,_⟩ := prune h bin cl loss
  obtain ⟨p,z,m⟩ := core_size h r e
  exact ⟨Nat.le_trans p (census_mono 1 1 (fun c => Nat.mul_le_mul_right _ (below c))),
    Nat.le_trans z (census_mono 1 1 (fun c => Nat.mul_le_mul_right _ (below c))),
    Nat.le_trans m (census_mono 1 1 below)⟩

end Ternary.Active.Refine.Foot.Extra
