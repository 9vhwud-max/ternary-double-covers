import Ternary.ReefNumberYield

/-! At every height the density price has only the smaller exponential factor. -/
namespace Ternary.ReefPieces
open Cycle Lift
set_option maxHeartbeats 9900000
set_option maxRecDepth 9906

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
open ReefNumber (Yield)
def price (B : Portal k F A) (h : Nat) := B.board.keys.length*(2*F)^h

theorem positive (B : Portal k F A) (h : Nat) : 0<price B h :=
  Nat.mul_pos (GroveRule.nonempty _) (Nat.pow_pos
    (Nat.mul_pos (by decide) (GroveBulk.positive B)))

theorem factor (B : Portal k F A) (q : k=2*A) (h : Nat) :
    B.board.keys.length*(k*F)^h=A^h*price B h := by
  have e : k*F=A*(2*F) := by rw [q]; ac_rfl
  rw [price,e,Nat.mul_pow,Nat.mul_left_comm]

end Ternary.ReefPieces
