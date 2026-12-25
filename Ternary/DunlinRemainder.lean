import Ternary.DunlinPivot

/-! An eight-dimensional integer price after eliminating the two highest paid ranks. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

set_option maxHeartbeats 2000000 in
theorem integer_price {a b c t e : Nat}
    (h₀ : 6≤3*a+2*b)
    (h₁ : 57456≤1848*a+1680*b+1248*c+672*t+192*e)
    (h₂ : 54288≤1672*a+1552*b+1152*c+624*t+192*e)
    (h₃ : 21264≤776*a+656*b+480*c+256*t+64*e)
    (h₄ : 5166≤627*a+462*b+188*c+24*t)
    (h₅ : 2982≤403*a+294*b+76*c+24*t)
    (h₆ : 3262≤383*a+294*b+116*c+16*t)
    (p : (a+2*b+4*c+8*t+16*e)%32=2) :
    62590≤5263*a+3134*b+1564*c+600*t+144*e := by
  apply Nat.le_of_not_lt; intro bad
  have f : a=0 := by clear p; omega
  subst a
  have g : b=3 ∨ b=5 := by omega
  rcases g with r|r
  · have u : c=15 := by clear p; omega
    have z : t=40 := by omega
    omega
  · have u : c=12 := by clear p; omega
    have z : t=25 ∨ t=26 := by clear p; omega
    rcases z with z|z <;> omega

theorem margin {L : List (Box 8)} (h : Double L) :
    62590 ≤ 5263*C L 0+3134*C L 1+1564*C L 2+600*C L 3+144*C L 4 := by
  have z0 := Hazel.lift_four (d:=7) (a:=231) (b:=174) (c:=92) (t:=24) (m:=2394) h
    (fun _ g => by have := extra7 g; omega)
  have z1 := Hazel.lift_four (d:=7) (a:=209) (b:=162) (c:=84) (t:=24) (m:=2262) h
    (fun _ g => by have := cut7 g; omega)
  have z2 := Hazel.lift_four (d:=7) (a:=97) (b:=66) (c:=36) (t:=8) (m:=886) h
    (fun _ g => by have := pivot7 g; omega)
  refine integer_price ?_ ?_ ?_ ?_ (extra8 h) (cut8 h).1 (cut8 h).2 (Hazel.mod32 h)
  · have := Hazel.base_price h; omega
  · omega
  · omega
  · omega

end Ternary.Dunlin
