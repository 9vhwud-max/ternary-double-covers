import Ternary.ReefQuotaClass

/-! The weighted color selection with a simultaneous volume guarantee. -/
namespace Ternary.ReefNumber
open Cycle Lift
set_option maxHeartbeats 9890000
set_option maxRecDepth 9896

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
open ReefLabels (plan)
variable {L : Nat}
theorem scale (e : M=G*L) (a : G*d≤r) :
    M*d+M*d≤2*L*r := by
  rw [e,←Nat.two_mul,Nat.mul_assoc 2,Nat.mul_comm G L,Nat.mul_assoc L]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)

theorem net (c : Coloring X M) (m : 0<M) (e : M=G*L)
    (u : Mean G X.rows) :
    ∃ r b, Built X.board.d r b ∧ M*b+2^X.board.d≤2*L*r := by
  apply ReefQuota.choose c m (2*L) M (2^X.board.d)
  have w : 2^X.board.d=(plan c).keys.length := X.board.len.symm
  rw [w]
  exact scale e (ReefLabels.mean c u)

end Ternary.ReefNumber
