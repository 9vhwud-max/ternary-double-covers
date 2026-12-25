import Ternary.TanagerCurves

/-! The old and new low-rank prices, and a compatible ceiling. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem lift6 (h : Double L) :
    47418≤903*C L 0+846*C L 1+732*C L 2+568*C L 3+368*C L 4+160*C L 5 := by
  have t := cut_ge (m:=2258) (f:=fun B => 129*C B 0+98*C B 1+68*C B 2+40*C B 3+16*C B 4)
    h (fun _ q => Curlew.six_price q)
  rw [cut_add,cut_add,cut_add,cut_add,cut_mul,cut_mul,cut_mul,cut_mul,cut_mul] at t
  unfold sumCuts at t
  rw [all_axes,all_axes,all_axes,all_axes,all_axes] at t
  simp only [Nat.reduceAdd] at t
  omega

theorem price7 (h : Double L) :
    29862≤945*C L 0+834*C L 1+676*C L 2+456*C L 3+192*C L 4 := by
  have := Hazel.lift_four (d:=6) (a:=135) (b:=94) (c:=60) (t:=24) (m:=1422)
    h (fun _ q => star6 q)
  omega

theorem low7 (h : Double L) :
    10374≤357*C L 0+330*C L 1+252*C L 2+152*C L 3+64*C L 4 := by
  have := Hazel.lift_four (d:=6) (a:=51) (b:=38) (c:=20) (t:=8) (m:=494)
    h (fun _ q => Wigeon.first q)
  omega

theorem ceiling (h : Double L) :
    3267*C L 0+1830*C L 1+812*C L 2+216*C L 3+183150≤1920*dep L := by
  have := lift6 h
  have := price7 h
  have := g7 h
  omega

end Ternary.Tanager
