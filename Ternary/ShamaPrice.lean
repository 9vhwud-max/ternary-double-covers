import Ternary.ShamaBlank

/-! An integral first and second rank trade on eight axes. -/
namespace Ternary.Shama
open Lower Chart
set_option maxHeartbeats 5680000
set_option maxRecDepth 5686

open Meadowlark Copperbird
open Joint hiding row
open Xenicus Sapayoa
variable {d : Nat} {B : List (Box (d+2))}

theorem eight_price {B : List (Box 8)} (h : StarLit B) (a : C B 0=0) :
    16≤2*C B 1+C B 2 ∧ (8≤C B 1 → 18≤2*C B 1+C B 2) := by
  have l := line_floor h a
  by_cases f : C B 1≤4
  · have := pair_bill h a 3 (by omega)
    omega
  by_cases g : C B 1≤6
  · have := pair_bill h a 2 (by omega)
    omega
  by_cases j : C B 1≤8
  · have := pair_bill h a 1 (by omega)
    omega
  omega

end Ternary.Shama
