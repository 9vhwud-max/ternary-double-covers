import Ternary.IberisInterestSignal

/-! The cap inequality with both observed reverse prices and the same scalar error. -/
namespace Ternary.IberisInterest
open Cycle Lift
set_option maxHeartbeats 18670000
set_option maxRecDepth 18676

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
theorem drift (H : Nat) (p : Signal v a l S B U)
    (r : 0<R) (e : singles B≤R^2) :
    2*a*(2*tax H B U (span (!v) B)+S*entire H B U)≤
    2*l*due H B U (span (!v) B)+l*R*(H*2^n) := by
  have i := Nat.mul_le_mul_left 2 (floor H B p)
  have u : 2*tax H B U (span v B)≤2*due H B U (span (!v) B)+H*R*2^n :=
    GentianCeiling.actual H v U r e
  have w := Nat.mul_le_mul_left l u
  grind

end Ternary.IberisInterest
