import Ternary.AracariLift

/-! The triangle price and a second step of equality descent. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem tri6 (h : Mixed A U) :
    108 ≤ 18*C A 0+16*C A 1+8*C A 2 +
      (36*C U 0+12*C U 1) := by
  have y := mix_lo h (fun B => 3*C B 0+2*C B 1)
    (fun B => 6*C B 0) 6 (fun _ _ h' => triangle h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem tri6_eq (h : Mixed A U)
    (w : 18*C A 0+16*C A 1+8*C A 2 +
      (36*C U 0+12*C U 1) = 108)
    (i : Fin 6) (v : Fin 3) :
    3*C (restrictList A i v) 0+2*C (restrictList A i v) 1 +
      (6*C (restrictList U i v) 0) = 6 := by
  apply attain h (fun B => 3*C B 0+2*C B 1)
    (fun B => 6*C B 0) 6 (fun _ _ h' => triangle h') ?_ i v
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
  omega

theorem descend_eq {A U : List (Box 5)} (h : Mixed A U)
    (w : 275*C A 0+358*C A 1+404*C A 2+392*C A 3+352*C A 4+320*C A 5 +
      (520*C U 0+512*C U 1+448*C U 2+384*C U 3+384*C U 4) = 13320)
    (i : Fin 5) (v : Fin 3) :
    55*C (restrictList A i v) 0+62*C (restrictList A i v) 1+52*C (restrictList A i v) 2+40*C (restrictList A i v) 3+32*C (restrictList A i v) 4 +
      (104*C (restrictList U i v) 0+76*C (restrictList U i v) 1+48*C (restrictList U i v) 2+48*C (restrictList U i v) 3) = 888 := by
  apply attain h (fun B => 55*C B 0+62*C B 1+52*C B 2+40*C B 3+32*C B 4)
    (fun B => 104*C B 0+76*C B 1+48*C B 2+48*C B 3) 888 (fun _ _ h' => Brambling.minus h') ?_ i v
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
  omega

end Ternary.Aracari
