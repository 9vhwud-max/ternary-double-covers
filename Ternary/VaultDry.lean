import Ternary.VaultLight
import Ternary.FoldPayRate
import Ternary.VaultRed

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical

private theorem offDark {y : Window 6} (m : count L y ≤ 2) : Purse.dark L y = 0 := by
  unfold Purse.dark
  exact ite_eq_right (by omega)

private theorem noRow {w : Window 6} (p : Flat w) (i : Fin 6) :
    Purse.row i (Purse.dark L) w = 0 := by
  by_cases a : i=0
  · subst i
    simp [Purse.row,Purse.light,p.1]
  have s (v) : Purse.dark L (put w i (some v)) = 0 := offDark (flatLight (stay p a v))
  have n : Purse.light i (put w i none) = 0 := by rw [Purse.light,axis_put_self,ite_eq_left rfl]
  simp [Purse.row,allAt,sum4,sum3,n,s]

private theorem noScan {w : Window 6} (p : Flat w) (M : Fin 6 → Nat) :
    Purse.scan M (Purse.dark L) w = 0 := by
  simp [Purse.scan,noRow p,sumI_zero]

theorem dryRoutes (M : Fin 6 → Nat) : Purse.routes L M x = 0 := by
  have no (i : Fin 6) : (if Gold L i x then
      allAt i (fun w => Purse.arm L w * Purse.scan M (Purse.dark L) w) x else 0) = 0 := by
    cases i using Fin.cases with
    | zero => exact ite_eq_right noZero
    | succ j =>
      have n : Purse.arm L (put x j.succ none) = 0 := by
        change Purse.arm L (arm j none) = 0
        simp [Purse.arm,masses]
      have s (v) := noScan (stay startFlat (Fin.succ_ne_zero j) v) M
      simp [allAt,sum4,sum3,n,s]
  unfold Purse.routes Purse.paths
  simp only [no,sumI_zero]

private theorem emptySum {f : Window 6 → Nat} (u : ∀ y, Purse.dark L y * f y = 0) :
    census 1 1 (fun y => Purse.dark L y * f y) = 0 := by
  rw [funext u,census_const,Nat.zero_mul]

theorem dryBoost : Purse.boosted L x = 0 := by
  apply emptySum (f:=fun y => Purse.weighted L y x)
  intro y;unfold Purse.weighted;split
  · rename_i q
    rw [offDark (dry3 q.2),Nat.zero_mul]
  exact Nat.mul_zero _

theorem dryFours : Purse.fours L x = 0 := by
  apply emptySum (f:=fun y => Purse.fourth L y x)
  intro y;unfold Purse.fourth;split
  · rename_i q
    rw [offDark (dry4 q.2),Nat.zero_mul]
  exact Nat.mul_zero _

theorem dryFives : Purse.fives L x = 0 := by
  apply emptySum (f:=fun y => Purse.fifth L y x)
  intro y;unfold Purse.fifth;split
  · rename_i q
    rw [offDark (dry5 q.2),Nat.zero_mul]
  exact Nat.mul_zero _

/-- No constant rates on these four ordinary routes help at this centre. -/
theorem dryAny (a b v c : Nat) : Purse.tariff2345 L a b v c x = 480 := by
  simp [Purse.tariff2345,bill24,dryRoutes,dryBoost,dryFours,dryFives]

theorem dryTariff : Purse.tariff2345 L 1 30 12 36 x = 480 := dryAny _ _ _ _

end Ternary.VaultEx
