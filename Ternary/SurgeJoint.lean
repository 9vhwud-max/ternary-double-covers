import Ternary.SurgeSink
import Ternary.SurgeLowRebate

namespace Ternary.Surge
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction PrismLow SurgeLow
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

/-- Keep the low-fee repricing and the whole line refund simultaneously. -/
theorem jointLow (h : Double L) (w : Five L)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (budget : 48*census 1 1 (charged L) + 36*census 1 1 (large L) + 12*census 1 1 (peak L) +
      24*census 1 1 (rough L) + 12*census 1 1 (stiff L) + 216*Prism.chosen g ≤
      112*census 1 1 (free L) + 84*census 1 1 (residue L) +
      216*census 1 1 (Prism.seen g) + 48*census 1 1 (Junction.high L) +
      4*census 1 1 (residual L) + 4*census 1 1 (rebate L) + profit L) :
    2^d < L.length := by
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
    have := SurgeLow.low (Nat.le_of_not_gt t)
    unfold PrismLow.residual;omega
  have a := census_mono 1 1 e
  simp only [census_add,census_mul,PrismLow.exchange h w] at a
  have := premium_stiff h w
  have := surplus h w
  have := compulsory h
  have := Prism.union h ok
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem oddJoint (h : Double L) (w : Five L) (q : UniqueFive L)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (budget : 93*4^d + 1728*Prism.chosen g ≤
      1728*census 1 1 (Prism.seen g) + 8*profit L + 896*census 1 1 (free L) +
      672*census 1 1 (residue L) + 384*census 1 1 (Junction.high L) +
      32*census 1 1 (Junction.spare L)) : 2^d < L.length := by
  have := Prism.union h ok
  have := odd_cap h w q
  apply pay h w;omega

end Ternary.Surge
