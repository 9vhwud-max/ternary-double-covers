import Ternary.PrismLowCash

/-! The bridge account and ordinary targets use disjoint funds. -/
namespace Ternary.PrismLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable (L : List (Box d)) (r : Vault.Menu d)

noncomputable def issued (x : Window d) := 20*Junction.bill L x + 20*debit L x

noncomputable def received (x : Window d) :=
  Vault.paid L r x + 20*cash L x + 20*slack L x

noncomputable def unpaid (x : Window d) := issued L x - received L r x

noncomputable def saved (x : Window d) := received L r x - issued L x

noncomputable def highFee (x : Window d) :=
  if 18 < Junction.bill L x then Vault.fee L r x else 0

variable {L r}

theorem combined (h : Double L) (w : Five L) (ok : Vault.Safe L r) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L +
      census 1 1 (Vault.bank L r) + census 1 1 (saved L r) ≤
    720*(2^d*L.length) + census 1 1 (unpaid L r) := by
  have a (y) : Vault.bank L r y + Vault.spend L r y =
      420*residue L y + 1080*dark L y := by
    unfold Vault.bank Vault.idle;rw [Nat.add_assoc,Nat.sub_add_cancel (ok y)]
  have b (x) : (20*Junction.bill L x + 20*debit L x) + saved L r x =
      unpaid L r x + (Vault.paid L r x + 20*cash L x + 20*slack L x) := by
    unfold saved unpaid issued received;omega
  have u := congrArg (census 1 1) (funext a)
  have v := congrArg (census 1 1) (funext b)
  rw [census_add,census_add,census_mul,census_mul] at u
  simp only [census_add,census_mul,Vault.balance,exchange h w] at v
  have := slack_bound h w
  unfold Vault.base;omega

theorem payment (r : Vault.Menu d) (e : 18 < Junction.bill L x) :
    unpaid L r x ≤ Vault.fee L r x := by
  have a := debit_cap L x
  simp [pot,(above (by omega : 12 < Junction.bill L x)).2] at a
  unfold unpaid issued received Vault.fee;omega

theorem ceiling (L : List (Box d)) (r : Vault.Menu d) (x : Window d) :
    unpaid L r x + 240*Junction.large L x ≤
      highFee L r x + 240*Junction.charged L x + 20*exception L x := by
  by_cases e : 18 < Junction.bill L x
  · have := payment r e
    simp only [highFee,e,Junction.large,Junction.charged,ite_true,
      show Junction.bill L x ≠ 0 by omega,ite_false]
    omega
  have := transfer (Nat.le_of_not_gt e)
  simp only [highFee,e,Junction.large,ite_false,unpaid,issued,received];omega

theorem global (h : Double L) (w : Five L) (ok : Vault.Safe L r) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L +
      census 1 1 (Vault.bank L r) + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + census 1 1 (highFee L r) +
      240*census 1 1 (Junction.charged L) + 20*census 1 1 (exception L) := by
  have := combined h w ok
  have a := census_mono 1 1 (ceiling L r)
  simp only [census_add,census_mul] at a;omega

theorem strict (h : Double L) (w : Five L) (ok : Vault.Safe L r)
    (cheap : census 1 1 (highFee L r) +
      240*census 1 1 (Junction.charged L) + 20*census 1 1 (exception L) ≤
      Vault.base L + census 1 1 (Vault.bank L r) + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L)) : 2^d < L.length := by
  have := global h w ok
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem after_high (h : Double L) (w : Five L) (ok : Vault.Safe L r)
    (u : Nat) (paid : census 1 1 (highFee L r) + u ≤ census 1 1 (Vault.bank L r)) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L + u +
      census 1 1 (saved L r) + 240*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 240*census 1 1 (Junction.charged L) +
      20*census 1 1 (exception L) := by
  have := global h w ok;omega

theorem constant12 (h : Double L) (w : Five L) (ok : Vault.Safe L r)
    (u : Nat) (paid : census 1 1 (highFee L r) + u ≤ census 1 1 (Vault.bank L r))
    (m : ∀ x, 12 < Junction.bill L x → Junction.bill L x ≤ 18 →
      Lone L x ∨ Junction.rigid L x < 4 ∧ SoundLinks L x) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L + u +
      census 1 1 (saved L r) + 240*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 240*census 1 1 (Junction.charged L) := by
  have e (x) : exception L x = 0 := by
    by_cases f : 12 < Junction.bill L x ∧ Junction.bill L x ≤ 18
    · exact waived (m x f.1 f.2)
    exact ite_eq_right f
  have a := after_high h w ok u paid
  rw [funext e,census_const] at a;omega

end Ternary.PrismLow
