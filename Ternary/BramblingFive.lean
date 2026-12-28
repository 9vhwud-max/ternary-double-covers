import Ternary.BramblingMinus

/-! Five prices on all fifteen four-dimensional sections. -/
namespace Ternary.Brambling
open Lower Chart
set_option maxHeartbeats 2520000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem plus5 (h : Mixed A U) :
    4230 ≤ 125*C A 0+162*C A 1+178*C A 2+156*C A 3+96*C A 4 +
      (250*C U 0+236*C U 1+184*C U 2+96*C U 3) := by
  have y := mix_lo h (fun B => 25*C B 0+28*C B 1+22*C B 2+12*C B 3)
    (fun B => 50*C B 0+34*C B 1+16*C B 2) 282 (fun _ _ h' => plus h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem minus5 (h : Mixed A U) :
    13320 ≤ 275*C A 0+358*C A 1+404*C A 2+392*C A 3+352*C A 4+320*C A 5 +
      (520*C U 0+512*C U 1+448*C U 2+384*C U 3+384*C U 4) := by
  have y := mix_lo h (fun B => 55*C B 0+62*C B 1+52*C B 2+40*C B 3+32*C B 4)
    (fun B => 104*C B 0+76*C B 1+48*C B 2+48*C B 3) 888 (fun _ _ h' => minus h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem price5 (h : Mixed A U) :
    2430 ≤ 45*C A 0+66*C A 1+87*C A 2+96*C A 3+72*C A 4 +
      (90*C U 0+108*C U 1+108*C U 2+72*C U 3) := by
  have y := mix_lo h (fun B => 9*C B 0+12*C B 1+13*C B 2+9*C B 3)
    (fun B => 18*C B 0+18*C B 1+12*C B 2) 162 (fun _ _ h' => third_price h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem short5 (h : Mixed A U) :
    180 ≤ 10*C A 0+12*C A 1+11*C A 2+6*C A 3 +
      (20*C U 0+16*C U 1+8*C U 2) := by
  have y := mix_lo h (fun B => 2*C B 0+2*C B 1+C B 2)
    (fun B => 4*C B 0+2*C B 1) 12 (fun _ _ h' => Woodhen.price4 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem tri5 (h : Mixed A U) :
    90 ≤ 15*C A 0+14*C A 1+8*C A 2 +
      (30*C U 0+12*C U 1) := by
  have y := mix_lo h (fun B => 3*C B 0+2*C B 1)
    (fun B => 6*C B 0) 6 (fun _ _ h' => triangle h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

end Ternary.Brambling
