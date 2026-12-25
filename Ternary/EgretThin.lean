import Ternary.EgretCord

/-! Linear projections for a strict counterexample to the new price. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {A : List (Box 6)} {z : Nat}

def bill (A : List (Box 6)) := 298*C A 0+233*C A 1+144*C A 2+77*C A 3+28*C A 4

structure Thin (A : List (Box 6)) (z : Nat) : Prop where
  double : Double A
  level : 129*C A 0+98*C A 1+68*C A 2+40*C A 3+16*C A 4=2226+32*z
  low : 3*C A 0+2*C A 1≥6
  even : 108≤18*C A 0+14*C A 1+6*C A 2
  ab : (C A 0+2*C A 1)%4=2
  abc : (C A 0+2*C A 1+4*C A 2)%8=2
  res : (C A 0+2*C A 1+4*C A 2+8*C A 3)%16=2
  bound : 221*C A 0+226*C A 1+60*C A 2+448*z≤1778
  short : 289*C A 0+246*C A 1+100*C A 2+28*C A 3+224*z≤2618
  top : 213*C A 0+146*C A 1+84*C A 2+32*C A 3≤2058+64*z
  floor : 698≤91*C A 0+66*C A 1+28*C A 2+8*C A 3+32*z

theorem thin (h : Double A) (p : bill A<4551) : ∃ z, Thin A z := by
  unfold bill at p
  let z := 10*A.length-Skylark.W A-24
  have q : 129*C A 0+98*C A 1+68*C A 2+40*C A 3+16*C A 4=2226+32*z := by
    have t := Skylark.depth_identity h
    unfold Skylark.phi at t
    have := Drake.six_price h
    unfold z; omega
  have m := Hazel.mod32 h
  have g := Avocet.even_price (by decide) (by decide) h
  refine ⟨z,h,q,Hazel.base_price h,by omega,Myrtle.low_mod h,by omega,by omega,?_,?_,?_,?_⟩
  · have := Wigeon.first h; omega
  · omega
  · have := Canary.section_price Canary.five h; omega
  · have := Canary.price6 h; omega

theorem Thin.small (u : Thin A z) : z≤1 ∧ C A 0+C A 1≤8 := by
  have := u.bound; have := u.even
  have := u.low
  omega

theorem Thin.up (u : Thin A z) :
    734≤151*C A 0+118*C A 1+28*C A 2+192*z := by
  have := u.top; have := u.floor
  omega

end Ternary.Egret
