import Ternary.WigeonNine

/-! Seven-dimensional balance at the second nonminimal pair count. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

theorem five_lines {d : Nat} {L : List (Box d)} (h : Double L)
    (a : C L 0=0) (b : C L 1=5) : 2*(d-2)≤C L 2 := by
  have := Myrtle.blank_half h a
  have := Myrtle.partition L
  have := Hazel.sparse h (m:=2) (by decide) (by omega)
  omega

set_option maxHeartbeats 2800000 in
theorem cut7 {L : List (Box 7)} (h : Double L) :
    2262≤209*C L 0+162*C L 1+84*C L 2+24*C L 3 := by
  have r := near h
  have n := Hazel.pair_price (by decide) h
  have p := Hazel.mod32 h
  have q := Hazel.base_price h
  by_cases a : C L 0=0
  · have s : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ 9≤C L 1 := by omega
    rcases s with b|b|b|b
    · have u := Nuthatch.small (by decide) h a b
      by_cases c : C L 2=12
      · have := Ibis.seven h a b c; omega
      omega
    · have := five_lines h a b; omega
    · have := Avocet.seven (by decide) h a b; omega
    · omega
  by_cases w : C L 0=2
  · have s : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases s with b|b|b|b
    · have := (Skylark.two_points (by decide) h w b).2.1 (by decide); omega
    · have := Avocet.two_two h w b; omega
    · have := Avocet.two_four (by decide) h w b; omega
    · omega
  by_cases z : C L 0=4
  · by_cases b : C L 1=1
    · have := Avocet.four_one h z b; omega
    omega
  omega

end Ternary.Falcon
