import Ternary.CurlewBound

/-! A four-term price retaining the new three-pair-side floors. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem star6 (h : Double A) :
    1422≤135*C A 0+94*C A 1+60*C A 2+24*C A 3 := by
  have r := (Petrel.six h).1
  have g := Hazel.base_price h
  have m := mod32 h
  by_cases k : 1674≤261*C A 0+154*C A 1+68*C A 2
  · omega
  have a : C A 0=0 ∨ C A 0=2 ∨ C A 0=4 ∨ C A 0=6 := by omega
  rcases a with a|a|a|a
  · have b : C A 1=3 ∨ C A 1=5 ∨ C A 1=7 ∨ C A 1=9 := by omega
    rcases b with b|b|b|b
    · have := Wigeon.first h; omega
    · have := five_lines h a b
      have c : C A 2=8 ∨ C A 2=10 ∨ C A 2=12 := by omega
      rcases c with c|c|c
      · have := Egret.raise h a b c; omega
      · have := Curlew.ten_pairs h a b c; omega
      · have := Curlew.twelve_pairs h a b c; omega
    · have := Avocet.seven (by decide) h a b
      have c : C A 2=5 ∨ C A 2=7 := by omega
      rcases c with c|c
      · have := Curlew.five_pairs h a b c; omega
      · have := Stilt.seven_pairs h a b c; omega
    · have c : C A 2=0 ∨ C A 2=2 ∨ C A 2=4 := by omega
      rcases c with c|c|c
      · have := Stilt.nine_small h a b c; omega
      · have := Stilt.nine_pairs h a b c; omega
      · omega
  · have := Egret.middle h (.inl a)
    have b : C A 1=0 ∨ C A 1=2 ∨ C A 1=4 ∨ C A 1=6 := by omega
    rcases b with b|b|b|b
    · have := Wigeon.first h; omega
    · have := Avocet.two_two h a b
      have : C A 2=11 := by omega
      omega
    · have := Avocet.two_four (by decide) h a b
      have : C A 2=6 := by omega
      omega
    · have e : C A 2=1 ∨ C A 2=3 := by omega
      rcases e with e|e <;> omega
  · have b : C A 1=1 ∨ C A 1=3 := by omega
    rcases b with b|b
    · have := Avocet.four_one h a b; omega
    have := Egret.middle h (.inr ⟨a,by omega⟩)
    omega
  have b : C A 1=0 := by omega
  have : C A 2=1 := by omega
  omega

end Ternary.Tanager
