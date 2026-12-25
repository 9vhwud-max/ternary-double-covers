import Ternary.DunlinSeven

/-! A second eight-dimensional price with larger coefficients at ranks zero to two. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

set_option maxHeartbeats 2800000 in
theorem extra8 {L : List (Box 8)} (h : Double L) :
    5166≤627*C L 0+462*C L 1+188*C L 2+24*C L 3 := by
  have r := Hazel.lift_four (d:=7) (a:=21) (b:=18) (c:=6) (t:=0) (m:=126) h
    (fun _ h => by have := Hazel.pair_price (by decide) h; omega)
  have n := Avocet.even_price (by decide) (by decide) h
  have p := Hazel.mod32 h
  have q := Hazel.base_price h
  by_cases a : C L 0=0
  · have s : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ 9≤C L 1 := by omega
    rcases s with b|b|b|b
    · have u := Nuthatch.uniform (by decide) h a b
      by_cases k : C L 2=15
      · have := Wagtail.eight h a b k; omega
      have e : C L 2=17 ∨ C L 2=19 ∨ 21≤C L 2 := by omega
      rcases e with c|c|c
      · have := Magpie.even_bound (by decide) (by decide) h a b (by omega); omega
      · have := Magpie.even_bound (by decide) (by decide) h a b (by omega); omega
      · omega
    · have := five_lines h a b; omega
    · have := Avocet.seven (by decide) h a b; omega
    · omega
  by_cases w : C L 0=2
  · have s : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases s with b|b|b|b
    · have := (Skylark.two_points (by decide) h w b).2.1 (by decide); omega
    · have := Avocet.two_two h w b; omega
    · have := Avocet.two_four (by decide) h w b; omega
    · by_cases k : C L 1=6
      · have e : C L 2=1 ∨ 3≤C L 2 := by omega
        rcases e with g|g
        · omega
        clear p; omega
      have e : 8≤C L 1 := by omega
      clear p; omega
  by_cases z : C L 0=4
  · by_cases b : C L 1=1
    · have := Avocet.four_one h z b; omega
    have e : 3≤C L 1 := by omega
    by_cases l : C L 1=3
    · by_cases k : C L 2=0
      · omega
      clear p; omega
    clear p; omega
  have g : 6≤C L 0 := by omega
  by_cases u : C L 0=6
  · by_cases k : C L 1=0
    · have : 1≤C L 2 := by omega
      clear p; omega
    clear p; omega
  clear p; omega

end Ternary.Dunlin
