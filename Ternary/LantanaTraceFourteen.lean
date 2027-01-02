import Ternary.LantanaTraceSix

/-! The full scale also holds when every window has at most fourteen marks. -/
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

theorem fourteen (h : Double L) (hd : 0<d) (cap : ∀ y, countAt L y≤14) :
    d*raiseTo (5*2^d) 1055812800 ≤
      raiseTo (56*d*L.length) 1055812800 * KolkwitziaRank.tariff 4 cost4 0 := by
  have z : tailCount L 4=0 := KolkwitziaTower.empty_tail
    (fun y => Nat.lt_of_le_of_lt (cap y) (by decide : 14<2^4))
  exact four_tail (u:=0) h hd (Nat.le_refl d) (by rw [z,Nat.mul_zero,Nat.zero_mul]; exact Nat.le_refl _)

end Ternary.LantanaTrace
