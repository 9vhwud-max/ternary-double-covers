import Ternary.EgretLow

/-! Exchange only whole units of seven-dimensional depth. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {L : List (Box 7)}

theorem mixed (h : Double L) :
    19274≤160*dep L+119*C L 0+158*C L 1+76*C L 2+24*C L 3 := by
  have d := (ticks seven h).2
  have u := refund h
  have n := near h
  have m := Hazel.mod32 h
  have p := Myrtle.low_mod h
  rcases rise h with ⟨a,b⟩|g
  · have := lowFees h a b; omega
  by_cases a : C L 0=0
  · by_cases y : C L 1=3 ∨ C L 1=5
    · have := lowFees h a y; omega
    have := Hazel.base_price h
    have : 7≤C L 1 := by omega
    clear m p; omega
  by_cases a2 : C L 0=2
  · have r : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases r with b|b|b|b
    · have := (Skylark.two_points (by decide) h a2 b).2.1 (by decide)
      have := Hazel.pair_price (by decide) h
      omega
    · have := Avocet.two_two h a2 b
      by_cases c : C L 2=12
      · omega
      have : 14≤C L 2 := by omega
      clear m p; omega
    · have := Avocet.two_four (by decide) h a2 b
      clear m p; omega
    · clear m p; omega
  have big : 4≤C L 0 := by omega
  have v : 110≤dep L := by omega
  have : 1≤C L 1 ∨ 6≤C L 0 := by omega
  clear m p
  omega

def sigma : Quote 7 := ⟨fun i => 5*curve 7 i+tariff 238 316 152 48 0 i,
    60418,fun L h => by
  rw [total_plus,total_scale,curve7 h]
  have k : total L (fun b => tariff 238 316 152 48 0 (pairs b))=
      238*C L 0+316*C L 1+152*C L 2+48*C L 3 := by
    simp only [tariff,total_plus,total_scale,Nat.zero_mul,Nat.add_zero]
    rfl
  rw [k]
  have := mixed h
  omega⟩

end Ternary.Egret
