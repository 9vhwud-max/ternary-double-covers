import Ternary.FoldStress
import Ternary.FoldMass

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


open Purse OuterPay

def slice (w : Window 6) := axis w 0 = none

theorem paid :
    fund Flat (tariff2345 L 1 30 12 36) + 6000 ≤ 420 * fund slice (residue L) := by
  apply pool292
  · have m : fund slice (residue L) = 292 := by
      unfold slice
      rw [fund_eq];exact mass292
    exact Nat.le_of_eq m.symm
  rw [fund_eq];exact Nat.le_of_eq size243

theorem removed :
    720*4^6 + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*fund (fun y => ¬ slice y) (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) + 6000 ≤
    720*(2^6*L.length) + fund (fun y => ¬ Flat y) (tariff2345 L 1 30 12 36) :=
  pool_one double bound (mask_cap bound (by decide)) slice Flat 6000 paid

theorem stress :
    Double L ∧ Five L ∧ L.length=353 ∧ HubBox.Peak L x b c ∧
    HubBox.Wheel L x b Fin.succ ∧ (∀ i, ¬Spans L x b c (rot Fin.succ i)) ∧
    (∀ i, ThinWing L x b c (rot Fin.succ i)) ∧
    (secondaries L x b c Fin.succ).length=6 ∧ (∀ a u v r, tariff2345 L a u v r x = 480) ∧
    Purse.unpaid L slice Flat = 0 ∧ 6000 ≤ spareCash L slice Flat := by
  refine ⟨double,bound,size,peak,cycle,noPanel,thinAll,by rw [sixOnly];rfl,dryAny,?_⟩
  have := paid
  unfold Purse.unpaid spareCash;omega

end Ternary.FoldEx
