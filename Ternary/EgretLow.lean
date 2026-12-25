import Ternary.EgretRefund

/-! A separate slope for the two low-line rows. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {L : List (Box 7)}

theorem lowFees (h : Double L) (a : C L 0=0) (b : C L 1=3 ∨ C L 1=5) :
    2154≤158*C L 1+76*C L 2+24*C L 3 := by
  have p := Hazel.mod32 h
  rcases b with b|b
  · have n := Hazel.pair_price (by decide) h
    have f := Nuthatch.small (by decide) h a b
    have g : C L 2=12 ∨ C L 2=14 ∨ C L 2=16 ∨ C L 2=18 ∨ 20≤C L 2 := by omega
    rcases g with c|c|c|c|c
    · have := Ibis.seven h a b c; omega
    · have x := Magpie.odd_bound (by decide) (by decide) h a b (.inl c)
      rw [ite_eq_left ⟨rfl,c⟩] at x
      omega
    · omega
    · omega
    · clear p; omega
  · have := five_lines h a b
    have := near h
    have g : C L 2=11 ∨ C L 2=13 ∨ 15≤C L 2 := by omega
    rcases g with c|c|c
    · omega
    · omega
    · clear p; omega

end Ternary.Egret
