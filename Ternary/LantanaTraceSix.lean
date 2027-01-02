import Ternary.LantanaEightTail

/-! Every window with at most six marks gives the full power improvement. -/
namespace Ternary.LantanaTrace
open Cycle Lift
set_option maxHeartbeats 20100000
set_option maxRecDepth 20106

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r q B p F n u : Nat} {L : List (Box d)}
open LantanaRoots LantanaAbsolute
open LantanaAdjust
open LantanaFour
open LantanaEight

theorem six (h : Double L) (hd : 0<d) (cap : ∀ y, countAt L y≤6) :
    d*raiseTo (5*2^d) 4356 ≤ raiseTo (24*d*L.length) 4356 * KolkwitziaRank.tariff 3 cost3 0 := by
  have z : tailCount L 3=0 := KolkwitziaTower.empty_tail
    (fun y => Nat.lt_of_le_of_lt (cap y) (by decide : 6<2^3))
  exact eight_tail (u:=0) h hd (Nat.le_refl d) (by rw [z,Nat.mul_zero,Nat.zero_mul]; exact Nat.le_refl _)

end Ternary.LantanaTrace
