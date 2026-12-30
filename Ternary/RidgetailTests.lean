import Ternary.RedcapHigh

/-! The width, tariff, size and conditional direction tests. -/
namespace Ternary.Ridgetail
open Lower Chart
set_option maxHeartbeats 5700000
set_option maxRecDepth 5706

open Meadowlark Copperbird
open Joint hiding row
open Shama Redcap

structure Tests (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Prop where
  r0 : 3192≤8*x0+9*x1+10*x2+11*x3+12*x4+13*x5+14*x6+15*x7+16*x8
  r1 : 2143260≤1470*x0+2450*x1+3780*x2+5775*x3+8400*x4+11088*x5+12960*x6+11200*x7
  r2 : 476280≤980*x0+1470*x1+1925*x2+2450*x3+2800*x4+2576*x5+1600*x6
  r3 : 85050≤525*x0+700*x1+750*x2+750*x3+600*x4+288*x5
  r4 : 4536≤84*x0+98*x1+81*x2+57*x3+24*x4
  r5 : 252≤14*x0+14*x1+8*x2+3*x3
  r6 : 72≤12*x0+10*x1+3*x2
  r7 : x0+x1+x2+x3+x4+x5+x6+x7+x8≤247
  start : x0=0 → 16≤2*x1+x2

theorem combine {u v a b : Nat} (n : Nat) (h : u≤v) (g : a≤b) :
    n*u+a≤n*v+b := Nat.add_le_add (Nat.mul_le_mul_left _ h) g

end Ternary.Ridgetail
