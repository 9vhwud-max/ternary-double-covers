import Ternary.TanagerPrices

/-! Four lifted inequalities in dimension eight. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

def fee {d : Nat} (a b c t e u : Nat) (B : List (Box d)) :=
  a*C B 0+b*C B 1+c*C B 2+t*C B 3+e*C B 4+u*C B 5

theorem distribute (M : List (Box 8)) (a b c t e u) :
    sumCuts (fee a b c t e u) M=
      a*(8*C M 0+2*C M 1)+b*(7*C M 1+4*C M 2)+c*(6*C M 2+6*C M 3)+
      t*(5*C M 3+8*C M 4)+e*(4*C M 4+10*C M 5)+u*(3*C M 5+12*C M 6) := by
  unfold fee
  rw [cut_add,cut_add,cut_add,cut_add,cut_add,cut_mul,cut_mul,cut_mul,
    cut_mul,cut_mul,cut_mul]
  unfold sumCuts
  rw [all_axes,all_axes,all_axes,all_axes,all_axes,all_axes]

theorem low8 (h : Double M) :
    5040≤312*C M 0+232*C M 1+160*C M 2+72*C M 3 := by
  have r := cut_ge (m:=210) (f:=fee 39 22 12 0 0 0) h (fun B g => by
    unfold fee; have := pair7 g; omega)
  rw [distribute] at r; omega

theorem rise8 (h : Double M) :
    200880≤2648*C M 0+2608*C M 1+2336*C M 2+1824*C M 3+1152*C M 4+480*C M 5 := by
  have r := cut_ge (m:=8370) (f:=fee 331 278 204 120 48 0) h (fun B g => by
    have u := (paid7 g).1
    unfold index at u; unfold fee; omega)
  rw [distribute] at r; omega

theorem crest8 (h : Double M) :
    396144≤7992*C M 0+7696*C M 1+6208*C M 2+4032*C M 3+1920*C M 4+480*C M 5 := by
  have r := cut_ge (m:=16506) (f:=fee 999 814 492 216 48 0) h (fun B g => by
    have u := (paid7 g).2.1
    unfold index at u; unfold fee; omega)
  rw [distribute] at r; omega

theorem top8 (h : Double M) :
    270864≤2312*C M 0+2384*C M 1+2208*C M 2+1856*C M 3+1408*C M 4+
      896*C M 5+384*C M 6 := by
  have r := cut_ge (m:=11286) (f:=fee 289 258 196 136 80 32) h (fun _ g => adjusted g)
  rw [distribute] at r; omega

end Ternary.Tanager
