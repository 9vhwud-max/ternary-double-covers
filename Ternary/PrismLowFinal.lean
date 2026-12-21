import Ternary.PrismLowArm

/-! Aggregate premiums over zero-bill arms, retaining heavy and star credits. -/
namespace Ternary.PrismLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}


noncomputable def rough (L : List (Box d)) (x : Window d) :=
  if 12 < Junction.bill L x ∧ Junction.bill L x ≤ 18 ∧ ¬ Smooth L x then 1 else 0

noncomputable def missing (L : List (Box d)) (x : Window d) :=
  Cascade.Adapt.load (entry L) x * smoothFlag L x

private theorem part (i : Fin d) (f : Window d → Nat) (x : Window d) (u : Cut) :
    f (put x i u) ≤ allAt i f x := by
  simp only [allAt,sum4,sum3]
  rcases u with _|a
  · omega
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

theorem link_count (s : Smooth L x) :
    3*ties L x ≤ cash L x + 3*missing L x := by
  obtain ⟨b,c,p⟩ := s
  have a : receiver L x = 1 := by simp [receiver,p.pair.1,five p.cap p.five]
  have u : smoothFlag L x = 1 := ite_eq_left ⟨b,c,p⟩
  unfold cash missing Cascade.Adapt.load Junction.ties
  rw [a,u,Nat.mul_one,Nat.mul_one,←sumI_mul,←sumI_mul,←sumI_add]
  apply sumI_mono;intro i
  split
  · rename_i q
    obtain ⟨v,k,m⟩ := q.2
    have e := (sameLine _ _ _ v).mpr q.1
    by_cases z : Junction.bill L (put x i v) = 0
    · have h : entry L i (put x i v) = 1 := ite_eq_left ⟨⟨k,m,z⟩,e⟩
      have t := part i (entry L i) x v
      omega
    have h := price_three m z e
    have t := part i (ticket L i) x v
    rw [ticket,ite_eq_left e] at t
    omega
  simp

theorem point_premium (L : List (Box d)) (x : Window d) :
    exception L x ≤ 6*rough L x + 3*missing L x := by
  by_cases a : 12 < Junction.bill L x ∧ Junction.bill L x ≤ 18
  case neg => rw [exception,ite_eq_right a];omega
  have b := a.1
  have c := a.2
  by_cases s : Smooth L x
  · have u := low_rigid s c b
    have := link_count s
    rw [exception,ite_eq_left a,ite_eq_right (by omega : ¬ 4 ≤ Junction.rigid L x)]
    omega
  simp only [rough,b,c,s,not_false_eq_true,and_self,ite_true]
  rw [exception,ite_eq_left a];split <;> omega

theorem shared (h : Double L) (w : Five L) :
    census 1 1 (missing L) ≤ 2*census 1 1 (zeroFlag L) := by
  have a := Cascade.Adapt.exchange (entry L) (smoothFlag L)
  have b := census_mono 1 1 (two_arms h w)
  rw [census_mul] at b
  exact Nat.le_trans (Nat.le_of_eq a.symm) b

theorem premium (h : Double L) (w : Five L) :
    census 1 1 (exception L) ≤
      6*census 1 1 (rough L) + 6*census 1 1 (zeroFlag L) := by
  have a := census_mono 1 1 (point_premium L)
  rw [census_add,census_mul,census_mul] at a
  have := shared h w;omega

theorem broad (h : Double L) (w : Five L) {r : Vault.Menu d} (ok : Vault.Safe L r) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L +
      census 1 1 (Vault.bank L r) + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + census 1 1 (highFee L r) +
      240*census 1 1 (Junction.charged L) +
      120*(census 1 1 (rough L) + census 1 1 (zeroFlag L)) := by
  have := global h w ok
  have := premium h w;omega

theorem cleared (h : Double L) (w : Five L) {r : Vault.Menu d} (ok : Vault.Safe L r)
    (u : Nat) (paid : census 1 1 (highFee L r) + u ≤ census 1 1 (Vault.bank L r))
    (cheap : 240*census 1 1 (Junction.charged L) +
      120*(census 1 1 (rough L) + census 1 1 (zeroFlag L)) ≤
      Vault.base L + u + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L)) : 2^d < L.length := by
  apply strict h w ok
  have := premium h w;omega

noncomputable def residual (L : List (Box d)) (x : Window d) :=
  slack L x + cash L x - (Junction.bill L x + debit L x)

private theorem raw_point (L : List (Box d)) (x : Window d) :
    Junction.bill L x + debit L x + residual L x ≤
      12*charged L x + 9*large L x + 3*peak L x + exception L x + slack L x + cash L x := by
  by_cases e : 18 < Junction.bill L x
  · have m := max_bill L x
    have a := debit_cap L x
    simp [pot,(above (by omega : 12 < Junction.bill L x)).2] at a
    simp only [residual,Junction.charged,Junction.large,peak,e,ite_true,
      show Junction.bill L x ≠ 0 by omega,ite_false]
    split <;> omega
  have := transfer (Nat.le_of_not_gt e)
  unfold residual;omega

theorem bare (h : Double L) (w : Five L) :
    180*4^d + 4*census 1 1 (single L) + 140*census 1 1 (free L) +
      105*census 1 1 (residue L) + 270*census 1 1 (dark L) +
      60*census 1 1 (Junction.high L) + 5*census 1 1 (Junction.spare L) +
      5*census 1 1 (residual L) ≤
    180*(2^d*L.length) + 60*census 1 1 (charged L) + 45*census 1 1 (large L) +
      15*census 1 1 (peak L) + 5*census 1 1 (exception L) := by
  have a := census_mono 1 1 (raw_point L)
  simp only [census_add,census_mul,exchange h w] at a
  have := slack_bound h w;omega

theorem bare_strict (h : Double L) (w : Five L)
    (low : 12*census 1 1 (charged L) + 9*census 1 1 (large L) + 3*census 1 1 (peak L) +
      6*(census 1 1 (rough L) + census 1 1 (zeroFlag L)) ≤
      28*census 1 1 (free L) + 21*census 1 1 (residue L) + 54*census 1 1 (dark L) +
      12*census 1 1 (Junction.high L) + census 1 1 (Junction.spare L) +
      census 1 1 (residual L)) : 2^d < L.length := by
  have := bare h w
  have := premium h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem nine {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    6145 + 4*census 1 1 (Junction.high R) + 18*census 1 1 (dark R) +
      7*census 1 1 (residue R) ≤
    4*census 1 1 (charged R) + 3*census 1 1 (large R) + census 1 1 (peak R) +
      2*(census 1 1 (rough R) + census 1 1 (zeroFlag R)) := by
  have := bare h w
  have := premium h w
  have := compulsory h;omega

end Ternary.PrismLow
