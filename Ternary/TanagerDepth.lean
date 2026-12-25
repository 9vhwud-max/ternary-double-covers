import Ternary.TanagerLifts

/-! The seventh depth floor is 108, with a rebate for point boxes. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem seven : Depth 7 108 := by
  intro L h
  have z := ticks Egret.seven h
  rcases Egret.rise h with ⟨a,b⟩|g
  · by_cases d : dep L≤107
    · have p := Egret.lowFees h a b
      have r := ceiling h
      have y : 3≤C L 1 ∧ 12≤C L 2 ∨ 5=C L 1 ∧ 11≤C L 2 := by
        rcases b with l|l
        · have := Hazel.pair_price (by decide) h; omega
        · have := five_lines h a l
          have := mod32 h; omega
      obtain ⟨l,c⟩ : C L 1=3 ∧ C L 2=12 := by
        have := mod32 h; omega
      have k : C L 3=32 := by omega
      have := price7 h
      have := lift6 h
      have := g7 h
      omega
    omega
  omega

theorem two109 (h : Double L) (a : C L 0=2) : 109≤dep L := by
  have n := near h
  have r := ceiling h
  have k : 13608+2511*C L 0+1110*C L 1+296*C L 2≤
      3267*C L 0+1830*C L 1+812*C L 2+216*C L 3 := by omega
  have := Myrtle.low_mod h
  have s : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
  rcases s with b|b|b|b
  · have := (Skylark.two_points (by decide) h a b).2.1 (by decide)
    have := Hazel.pair_price (by decide) h; omega
  · have := Avocet.two_two h a b; omega
  · have := Avocet.two_four (by decide) h a b; omega
  · omega

theorem adjusted (h : Double L) :
    11286≤289*C L 0+258*C L 1+196*C L 2+136*C L 3+80*C L 4+32*C L 5 := by
  have := g7 h
  have := (ticks seven h).2
  have := Egret.refund h
  have := Myrtle.low_mod h
  by_cases a : C L 0=2
  · have := two109 h a; omega
  have u : C L 0=0 ∨ C L 0=4 ∨ 6≤C L 0 := by omega
  rcases u with t|t|t <;> omega

end Ternary.Tanager
