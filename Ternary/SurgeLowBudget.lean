import Ternary.SurgeLowSeat

/-! Reprice the premium by actual arm use. -/
namespace Ternary.SurgeLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}
variable {i j k l : Fin d} {z p : Window d} {b c e f g a : Box d}


theorem premium (L : List (Box d)) :
    census 1 1 (exception L) ≤
      6*census 1 1 (rough L) + 3*census 1 1 (touch L) := by
  let M := Cascade.Adapt.load (entry L)
  have p (x) : exception L x ≤ 6*rough L x + 3*(M x * target L x) := by
    by_cases q : 12 < Junction.bill L x ∧ Junction.bill L x ≤ 18
    case neg => rw [exception,ite_eq_right q];omega
    have e := point_premium L x
    have v : target L x = smoothFlag L x := by simp [target,smoothFlag,Premium,q]
    rw [v];exact e
  have a := census_mono 1 1 p
  rw [census_add,census_mul,census_mul] at a
  have b : census 1 1 (touch L) = census 1 1 (fun x => M x * target L x) :=
    Cascade.Adapt.exchange (entry L) (target L)
  rw [b];exact a

theorem premium_thin (h : Double L) (w : Five L) :
    census 1 1 (exception L) ≤
      6*census 1 1 (rough L) + 3*census 1 1 (thin L) := by
  have := premium L
  have := census_mono 1 1 (thin_cap h w);omega

theorem premium_stiff (h : Double L) (w : Five L) :
    census 1 1 (exception L) ≤
      6*census 1 1 (rough L) + 3*census 1 1 (stiff L) +
      census 1 1 (Junction.spare L) := by
  have := premium_thin h w
  have a := census_mono 1 1 (stiff_cap L)
  rw [census_mul,census_add,census_mul] at a;omega

theorem sharpen (h : Double L) (w : Five L) {r : Vault.Menu d} (ok : Vault.Safe L r) :
    720*4^d + 16*census 1 1 (single L) + Vault.base L +
      census 1 1 (Vault.bank L r) + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + census 1 1 (highFee L r) +
      240*census 1 1 (Junction.charged L) +
      120*census 1 1 (rough L) + 60*census 1 1 (thin L) := by
  have := PrismLow.global h w ok
  have := premium_thin h w;omega

theorem remove (h : Double L) (w : Five L) {r : Vault.Menu d} (ok : Vault.Safe L r)
    (u : Nat) (paid : census 1 1 (highFee L r) + u ≤ census 1 1 (Vault.bank L r))
    (quiet : census 1 1 (rough L) = 0) (light : census 1 1 (stiff L) = 0) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) + u +
      240*census 1 1 (Junction.high L) + census 1 1 (saved L r) +
      240*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 240*census 1 1 (Junction.charged L) := by
  have a := after_high h w ok u paid
  unfold Vault.base at a
  have := premium_stiff h w;omega

theorem strict (h : Double L) (w : Five L)
    (low : 12*census 1 1 (charged L) + 9*census 1 1 (large L) + 3*census 1 1 (peak L) +
      6*census 1 1 (rough L) + 3*census 1 1 (stiff L) ≤
      28*census 1 1 (free L) + 21*census 1 1 (residue L) + 54*census 1 1 (dark L) +
      12*census 1 1 (Junction.high L) + census 1 1 (residual L)) : 2^d < L.length := by
  have := PrismLow.bare h w
  have := premium_stiff h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem nine {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    6145 + 4*census 1 1 (Junction.high R) + 18*census 1 1 (dark R) +
      7*census 1 1 (residue R) ≤
    4*census 1 1 (charged R) + 3*census 1 1 (large R) + census 1 1 (peak R) +
      2*census 1 1 (rough R) + census 1 1 (stiff R) := by
  have := PrismLow.bare h w
  have := premium_stiff h w
  have := compulsory h;omega

end Ternary.SurgeLow
