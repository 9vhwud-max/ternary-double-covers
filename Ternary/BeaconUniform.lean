import Ternary.AuroraSwitch

namespace Ternary.Beacon
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Aurora AuroraPay
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {A : Bands d} {b : Box d}

/-- Maximum surcharge after removing heavy windows and expensive centres. -/
theorem premium (h : Double L) (w : Five L) (x : Window d) :
    debit L x + 24*dark L x + 6*residue L x + 12*Junction.large L x ≤
      6*count L x := by
  have a := dominance h w x
  have c := carry_formula h x
  change count L x % 4 + 2*carry L x = 2 at c
  unfold Surge.bright at a
  by_cases e : 18 < Junction.bill L x
  · have t := Junction.large_full e
    have v := (Junction.branches (by omega : Junction.bill L x ≠ 0)).1.1
    have u := Front.subset L x
    have := Front.limited L x
    simp [v,dark,residue,surplusMark,Junction.large,e] at a ⊢
    split at a <;> omega
  simp [Junction.large,e,residue,surplusMark,dark]
  split at a <;> split <;> omega

theorem lightBill (h : Double L) (w : Five L) :
    10*census 1 1 (Junction.bill L) + 144*census 1 1 (dark L) +
      36*census 1 1 (residue L) + 72*census 1 1 (Junction.large L) ≤
      36*(2^d*L.length) := by
  have p := census_mono 1 1 (premium h w)
  simp only [census_add,census_mul,census_count] at p
  have := onlyEnds h w
  omega

/-- Equivalent to a 1/19 threshold when only heavy sites are retained. -/
theorem positiveLedger (h : Double L) (w : Five L) :
    720*4^d + 16*census 1 1 (single L) + 1368*census 1 1 (dark L) +
      492*census 1 1 (residue L) + 144*census 1 1 (Junction.large L) +
      5*(Surge.profit L + 112*census 1 1 (free L) + 48*census 1 1 (Junction.high L) +
        4*census 1 1 (Junction.spare L) + 4*census 1 1 (PrismLow.slack L)) ≤
      792*(2^d*L.length) := by
  have := lightBill h w
  have := Surge.surplus h w
  omega

theorem nineteen (h : Double L) (w : Five L) {g : Fin d → Window d → Nat}
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (gain : 4^d + 19*Prism.chosen g ≤ 19*census 1 1 (Prism.seen g)) :
    2^d < L.length := by
  have := positiveLedger h w
  have := compulsory h
  have := Prism.union h ok
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl]
  omega

theorem combine {n : Nat} {R : List (Box (n+1))} {g : Fin (n+1) → Window (n+1) → Nat}
    (h : Double R) (w : Five R) (s : Selector n)
    (ok : ∀ i x, g i x ≤ Prism.source R i x)
    (gain : 72*4^(n+1) + 1368*Prism.chosen g ≤ 1368*joined R s g +
      492*census 1 1 (rest R s) + 144*census 1 1 (Junction.large R) + 5*carryOver R) :
    2^(n+1) < R.length := by
  have := positiveLedger h w
  have := rest_le s h
  have := compulsory h
  have a : joined R s g ≤ census 1 1 (dark R) + Prism.chosen g :=
    Prism.unionWith h ok _ (flagged_le s h)
  unfold carryOver at gain
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl]
  omega

end Ternary.Beacon
