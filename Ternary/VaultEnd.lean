import Ternary.VaultOutside
import Ternary.VaultStress

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000

open Purse OuterPay

/-- A sufficient test using the residual after clearing the expensive part. -/
theorem afterEcho {B : List (Box 6)} (h : Double B) (w : Five B) (v : oddSlice B 0 none = raw)
    (same : ∀ t ∈ B, isPair t.1 = 0 → t.1 = .one 0)
    (cheap : fund (fun y => ¬18 < Junction.bill B y) (Junction.bill B) ≤ 2106 +
       21*census 1 1 (residue B) + 54*fund (fun y => ¬sibling y) (dark B)) :
    census 1 1 (Junction.bill B) ≤ 21*census 1 1 (residue B) + 54*census 1 1 (dark B) := by
  have := robust h w v same
  have := cut sibling (dark B)
  have := cut (fun y => 18 < Junction.bill B y) (Junction.bill B)
  omega

theorem stress :
    Double L ∧ Five L ∧ L.length=281 ∧ HubBox.Peak L x b c ∧
    HubBox.Wheel L x b Fin.succ ∧ (∀ i, ¬Spans L x b c (rot Fin.succ i)) ∧
    (∀ i, ThinWing L x b c (rot Fin.succ i)) ∧
    (secondaries L x b c Fin.succ).length=6 ∧ Junction.bill L x = 24 ∧ slice x ∧
    (∀ a u v r, tariff2345 L a u v r x = 480) ∧
    (∀ y, slice y → count L y ≤ 2) ∧ fund slice (residue L) = 0 ∧
    fund slice (dark L) = 0 ∧ 135 ≤ fund sibling (dark L) ∧
    census 1 1 (Junction.bill L) + 4512 ≤ 21 * fund (fun y => ¬slice y) (residue L) :=
  ⟨double,bound,size,peak,cycle,noPanel,thinAll,by rw [sixOnly];rfl,bill24,rfl,dryAny,
    fun _ h => quietSlice h,emptyBank.1,emptyBank.2,forced double visible mono,cleared⟩

theorem noPositiveFloor (k : Nat) (pos : 0 < k) :
    ¬ (∀ A : List (Box 6), Double A → Five A → ∀ y, slice y →
        18 < Junction.bill A y → k ≤ fund slice (residue A)) := by
  intro all
  have v := all L double bound x rfl (by rw [bill24];decide)
  rw [emptyBank.1] at v
  exact Nat.not_le_of_lt pos v

end Ternary.VaultEx
