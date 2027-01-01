import Ternary.SorrelCombinedDifference

/-! A finite rational coefficient filter. -/
namespace Ternary.SorrelCombined
open Cycle Lift
set_option maxHeartbeats 14470000
set_option maxRecDepth 14476

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
theorem filter (l : 8≤k^n) (r : 0<k) (s : 1≤m)
    (u : ∀ v, 0≤U v) (v : ∀ w, 0≤V w)
    (p : 0≤a) (q : tot (sets n) (fun w => U w-V w)=0)
    (h : Band (sets n) (weight k n) (fun w => U w-V w) (96*m) a) :
    half*U (emptySet n) ≤ SorrelReduction.bill n m V (k^m) ((k^m)^384)+9^(96*m)*a :=
  Rat.le_trans (SorrelOrigin.keep l r s u) (Rat.le_trans (trap h p q)
    (Rat.add_le_add_right.mpr (SorrelReduction.evaluations r n m v)))

end Ternary.SorrelCombined
