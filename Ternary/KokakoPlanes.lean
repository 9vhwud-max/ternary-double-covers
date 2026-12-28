import Ternary.KokakoRanks

/-! Three prices on the same ninety three-axis restrictions. -/
namespace Ternary.Kokako
open Lower Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem first (h : Mixed A U) :
    540 ≤ 30*C A 0 + 36*C A 1 + 36*C A 2 + 24*C A 3 +
      (60*C U 0 + 48*C U 1 + 24*C U 2) := by
  have y := mix_lo h (fun B => 3*C B 0+3*C B 1+2*C B 2)
    (fun B => 6*C B 0+3*C B 1) 18 (fun _ _ h' => first4 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem second (h : Mixed A U) :
    8100 ≤ 150*C A 0 + 228*C A 1 + 312*C A 2 + 360*C A 3 + 288*C A 4 +
      (300*C U 0 + 360*C U 1 + 360*C U 2 + 240*C U 3) := by
  have y := mix_lo h (fun B => 15*C B 0+21*C B 1+24*C B 2+18*C B 3)
    (fun B => 30*C B 0+30*C B 1+20*C B 2) 270 (fun _ _ h' => second4 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem third (h : Mixed A U) :
    C A 3+8*C A 4+40*C A 5+(6*C U 3+48*C U 4+240*C U 5) ≤ 540 := by
  have y := mix_hi h (fun B => C B 3+8*C B 4)
    (fun B => 6*C B 3+48*C B 4) 72 (fun _ _ h' => third4 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

end Ternary.Kokako
