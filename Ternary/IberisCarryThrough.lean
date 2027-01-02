import Ternary.IberisCarryInitial

/-! All price levels with a single allowance for drift. -/
namespace Ternary.IberisCarry
open Cycle Lift
set_option maxHeartbeats 18680000
set_option maxRecDepth 18686

open Lower Chart
open HyacinthAtom (debit)
open GentianLedger (whole kept advance)
open GentianZone (within)
open GentianChannels (span)
open GentianVariance (singles)
open IberisOrder IberisWeave IberisFinal IberisPrefix IberisQuota IberisAmount
variable {n H R S l a k : Nat} {v : Bool} {B C : Box n} {U A : List (Box n)}
variable {f g : Box n → Nat}
open IberisAnchor
open IberisSelect
open IberisSort
open IberisBudget
open IberisInterest
theorem through (H k : Nat) (p : Signal v a l S B U)
    (r : 0<R) (e : singles B≤R^2) (s : 0<S) :
    2*a*S*entire H B (sweep (span (!v) B) U k) ≤
    l*S*retain H B (sweep (span (!v) B) U k)+l*R*(H*2^n) := by
  let f := span (!v) B
  exact IberisAccount.sweep
    (D:=fun i => entire H B (sweep f U i)) (C:=fun i => tax H B (sweep f U i) f)
    (K:=fun i => retain H B (sweep f U i)) (A:=fun i => due H B (sweep f U i) f)
    (initial H B U f) s (fun i => drift H (restrict p i) r e)
    (fun i => whole_step H i f U B) (fun i => retained_step H i f U B) k

end Ternary.IberisCarry
