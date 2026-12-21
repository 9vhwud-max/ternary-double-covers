import Ternary.SurgeLowBudget

/-! Eliminate the low fives with at most one rigid line and charged links. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


noncomputable def rebate (L : List (Box d)) (x : Window d) :=
  if 0 < Junction.bill L x ∧ Junction.bill L x ≤ 18 then
    if crowd L x = 4 ∧ ports L x = 0 then 12 - Junction.bill L x
    else if crowd L x = 5 ∧ SoundLinks L x then
      min 12 (28 - (2*Front.degree L x + 6*Junction.rigid L x))
    else 0
  else 0

theorem low (a : Junction.bill L x ≤ 18) :
    (Junction.bill L x + debit L x - (slack L x + cash L x)) + rebate L x ≤
      12*charged L x + exception L x := by
  have t := transfer a
  unfold rebate
  split
  case isFalse => omega
  rename_i e
  have c : charged L x = 1 := ite_eq_right (by omega)
  have m := branches (by omega : Junction.bill L x ≠ 0)
  split
  · rename_i q
    have d : debit L x = 0 := by
      have f (i) : PrismLow.ticket L i x = 0 := by simp [PrismLow.ticket,PrismLow.price,q.2]
      rw [PrismLow.debit,funext f,sumI_zero]
    omega
  split
  · rename_i q
    have b := debit_cap L x
    simp [pot,q.1] at b
    have := linked_cash m.1.1 q.1 q.2
    have := m.2
    have := q.1;omega
  omega

theorem light_five (r : Vault.Menu d) (t : crowd L x = 5) (s : SoundLinks L x)
    (a : Junction.rigid L x ≤ 1) : PrismLow.unpaid L r x = 0 := by
  have b := debit_cap L x
  simp [pot,t] at b
  unfold PrismLow.unpaid issued received
  by_cases q : Junction.bill L x = 0
  · omega
  have m := branches q
  have := linked_cash m.1.1 t s
  have := m.2
  have := limited L x;omega

theorem half_five (r : Vault.Menu d) (t : crowd L x = 5) (s : SoundLinks L x)
    (a : Junction.rigid L x ≤ 2) : PrismLow.unpaid L r x ≤ 120 := by
  have b := debit_cap L x
  simp [pot,t] at b
  unfold PrismLow.unpaid issued received
  by_cases q : Junction.bill L x = 0
  · omega
  have m := branches q
  have := linked_cash m.1.1 t s
  have := m.2
  have := limited L x;omega

theorem priced (h : Double L) (w : Five L) {r : Vault.Menu d} (ok : Vault.Safe L r) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L +
      census 1 1 (Vault.bank L r) + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L) + 20*census 1 1 (rebate L) ≤
    720*(2^d*L.length) + census 1 1 (highFee L r) +
      240*census 1 1 (Junction.charged L) + 20*census 1 1 (exception L) := by
  have e (x) : PrismLow.unpaid L r x + 240*Junction.large L x + 20*rebate L x ≤
      highFee L r x + 240*Junction.charged L x + 20*exception L x := by
    by_cases m : 18 < Junction.bill L x
    · have a : rebate L x = 0 := ite_eq_right (by omega)
      rw [a,Nat.mul_zero,Nat.add_zero]
      exact PrismLow.ceiling L r x
    have a := low (Nat.le_of_not_gt m)
    simp only [Junction.large,m,ite_false,PrismLow.unpaid,issued,received];omega
  have a := census_mono 1 1 e
  simp only [census_add,census_mul] at a
  have := combined h w ok;omega

theorem bare (h : Double L) (w : Five L) :
    180*4^d + 4*census 1 1 (single L) + 140*census 1 1 (free L) +
      105*census 1 1 (residue L) + 270*census 1 1 (dark L) +
      60*census 1 1 (Junction.high L) + 5*census 1 1 (Junction.spare L) +
      5*census 1 1 (residual L) + 5*census 1 1 (rebate L) ≤
    180*(2^d*L.length) + 60*census 1 1 (charged L) + 45*census 1 1 (large L) +
      15*census 1 1 (peak L) + 5*census 1 1 (exception L) := by
  have e (x) : Junction.bill L x + debit L x + residual L x + rebate L x ≤
      12*charged L x + 9*large L x + 3*peak L x + exception L x + slack L x + cash L x := by
    by_cases t : 18 < Junction.bill L x
    · have m := max_bill L x
      have a := debit_cap L x
      simp [pot,(above (by omega : 12 < Junction.bill L x)).2] at a
      have b : rebate L x = 0 := ite_eq_right (by omega)
      simp only [b,PrismLow.residual,Junction.charged,Junction.large,peak,t,ite_true,
        show Junction.bill L x ≠ 0 by omega,ite_false]
      split <;> omega
    have := low (Nat.le_of_not_gt t)
    unfold PrismLow.residual;omega
  have a := census_mono 1 1 e
  simp only [census_add,census_mul,PrismLow.exchange h w] at a
  have := PrismLow.slack_bound h w;omega

theorem clear (h : Double L) (w : Five L)
    (pay : 12*census 1 1 (charged L) + 9*census 1 1 (large L) + 3*census 1 1 (peak L) +
      6*census 1 1 (rough L) + 3*census 1 1 (stiff L) ≤
      28*census 1 1 (free L) + 21*census 1 1 (residue L) + 54*census 1 1 (dark L) +
      12*census 1 1 (Junction.high L) + census 1 1 (residual L) +
      census 1 1 (rebate L)) : 2^d < L.length := by
  have := bare h w
  have := premium_stiff h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.SurgeLow
