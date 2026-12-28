import Ternary.WaxbillLower

/-! The two prices summed over fifteen sections. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem high5 (h : Mixed A U) :
    20430 ≤ 645*C A 0+794*C A 1+866*C A 2+792*C A 3+528*C A 4 +
      (1050*C U 0+996*C U 1+864*C U 2+576*C U 3) := by
  have y := mix_lo h (fun B => 129*C B 0+134*C B 1+110*C B 2+66*C B 3)
    (fun B => 210*C B 0+144*C B 1+96*C B 2) 1362 (fun _ _ h' => upper h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem under5 (h : Mixed A U) :
    96660 ≤ 1535*C A 0+2014*C A 1+2456*C A 2+2768*C A 3+2912*C A 4+2880*C A 5 +
      (2700*C U 0+2952*C U 1+3024*C U 2+3168*C U 3+3456*C U 4) := by
  have y := mix_lo h (fun B => 307*C B 0+350*C B 1+352*C B 2+328*C B 3+288*C B 4)
    (fun B => 540*C B 0+468*C B 1+384*C B 2+432*C B 3) 6444 (fun _ _ h' => lower h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

end Ternary.Waxbill
