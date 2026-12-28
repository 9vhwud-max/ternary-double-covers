import Ternary.AracariSix

/-! Paired prices from all 135 four-axis sections, with descent at equality. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem plus6 (h : Mixed A U) :
    38070 ≤ 375*C A 0+530*C A 1+680*C A 2+768*C A 3+720*C A 4+480*C A 5 +
      (750*C U 0+840*C U 1+840*C U 2+696*C U 3+384*C U 4) := by
  have y := mix_lo h (fun B => 125*C B 0+162*C B 1+178*C B 2+156*C B 3+96*C B 4)
    (fun B => 250*C B 0+236*C B 1+184*C B 2+96*C B 3) 4230 (fun _ _ h' => Brambling.plus5 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem plus6_eq (h : Mixed A U)
    (w : 375*C A 0+530*C A 1+680*C A 2+768*C A 3+720*C A 4+480*C A 5 +
      (750*C U 0+840*C U 1+840*C U 2+696*C U 3+384*C U 4) = 38070)
    (i : Fin 6) (v : Fin 3) :
    125*C (restrictList A i v) 0+162*C (restrictList A i v) 1+178*C (restrictList A i v) 2+156*C (restrictList A i v) 3+96*C (restrictList A i v) 4 +
      (250*C (restrictList U i v) 0+236*C (restrictList U i v) 1+184*C (restrictList U i v) 2+96*C (restrictList U i v) 3) = 4230 := by
  apply attain h (fun B => 125*C B 0+162*C B 1+178*C B 2+156*C B 3+96*C B 4)
    (fun B => 250*C B 0+236*C B 1+184*C B 2+96*C B 3) 4230 (fun _ _ h' => Brambling.plus5 h') ?_ i v
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
  omega

theorem minus6 (h : Mixed A U) :
    119880 ≤ 825*C A 0+1170*C A 1+1524*C A 2+1800*C A 3+1920*C A 4+1920*C A 5+1920*C A 6 +
      (1560*C U 0+1800*C U 1+1920*C U 2+1920*C U 3+1920*C U 4+1920*C U 5) := by
  have y := mix_lo h (fun B => 275*C B 0+358*C B 1+404*C B 2+392*C B 3+352*C B 4+320*C B 5)
    (fun B => 520*C B 0+512*C B 1+448*C B 2+384*C B 3+384*C B 4) 13320 (fun _ _ h' => Brambling.minus5 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem minus6_eq (h : Mixed A U)
    (w : 825*C A 0+1170*C A 1+1524*C A 2+1800*C A 3+1920*C A 4+1920*C A 5+1920*C A 6 +
      (1560*C U 0+1800*C U 1+1920*C U 2+1920*C U 3+1920*C U 4+1920*C U 5) = 119880)
    (i : Fin 6) (v : Fin 3) :
    275*C (restrictList A i v) 0+358*C (restrictList A i v) 1+404*C (restrictList A i v) 2+392*C (restrictList A i v) 3+352*C (restrictList A i v) 4+320*C (restrictList A i v) 5 +
      (520*C (restrictList U i v) 0+512*C (restrictList U i v) 1+448*C (restrictList U i v) 2+384*C (restrictList U i v) 3+384*C (restrictList U i v) 4) = 13320 := by
  apply attain h (fun B => 275*C B 0+358*C B 1+404*C B 2+392*C B 3+352*C B 4+320*C B 5)
    (fun B => 520*C B 0+512*C B 1+448*C B 2+384*C B 3+384*C B 4) 13320 (fun _ _ h' => Brambling.minus5 h') ?_ i v
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
  omega

end Ternary.Aracari
