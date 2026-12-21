import Ternary.PrismScore
import Ternary.PrismFree
import Ternary.PrismLowFinal

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {g : Fin d → Window d → Nat}

theorem strict (h : Double L) (w : Five L) (ok : ∀ i x, g i x ≤ source L i x)
    (budget : 12*4^d + 210*chosen g ≤ 210*census 1 1 (seen g) +
      77*census 1 1 (residue L) + 12*census 1 1 (Junction.large L)) :
    2^d < L.length := by
  have := unionPay h w ok budget
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

/-- A second test on the same union, not an additional use of its credits. -/
theorem withPremium (h : Double L) (w : Five L) (ok : ∀ i x, g i x ≤ source L i x)
    (budget : 12*census 1 1 (Junction.charged L) + 9*census 1 1 (Junction.large L) +
      3*census 1 1 (Purse.peak L) + 6*(census 1 1 (PrismLow.rough L) +
      census 1 1 (PrismLow.zeroFlag L)) + 54*chosen g ≤
      28*census 1 1 (free L) + 21*census 1 1 (residue L) + 54*census 1 1 (seen g) +
      12*census 1 1 (Junction.high L) + census 1 1 (Junction.spare L) +
      census 1 1 (PrismLow.residual L)) : 2^d < L.length := by
  have := union h ok
  apply PrismLow.bare_strict h w;omega

theorem mixed {A : List (Box 6)} (h : Double A) (v : Visible A) :
    5 ≤ fund (fun y => ¬VaultEx.slice y) (dark A) ∧
    (Five A → (∀ i j, i ≠ j → 135 ≤ wing A i + wing A j) ∧
     270 ≤ fund (fun y => ¬VaultEx.slice y) (dark A) ∧
     census 1 1 (Junction.bill A) ≤ 12521 ∧
     census 1 1 (Junction.bill A) + 2059 ≤
       54 * fund (fun y => ¬VaultEx.slice y) (dark A)) :=
  ⟨fiveEchoes v h,fun w => ⟨fixedPair v h w,clear v h w⟩⟩

end Ternary.Prism
