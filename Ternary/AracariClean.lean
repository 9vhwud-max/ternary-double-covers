import Ternary.AracariPoint

/-! In a full-mask child, the upper price forces all masks. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem cap5 (h : Mixed A U) :
    C A 4+10*C A 5+9*C U 4+90*C U 5≤135 := by
  have t := mix_hi h (fun B => C B 4) (fun B => 9*C B 4) 9 (fun _ _ x => cap4 x)
  simp only [Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at t
  omega

theorem all_points (h : Mixed A U) (s : C A 0+C A 1+C A 2=0)
    (m : C U 0=1) (q :
    275*C A 0+358*C A 1+404*C A 2+392*C A 3+352*C A 4+320*C A 5 +
      (520*C U 0+512*C U 1+448*C U 2+384*C U 3+384*C U 4) = 13320) : C U 1=5 := by
  have e (i v) : C (restrictList U i v) 0=1 := by
    apply point (letter h i v) _ (descend_eq h q i v)
    clear q
    have b0 := section_cap A i v 0
    have b1 := section_cap A i v 1
    simp only [Nat.reduceAdd] at b0 b1
    omega
  clear q
  have t := all_axes U 0
  simp only [e,sum3,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at t
  have u : sumI (fun _ : Fin 5 => 3)=15 := by decide
  omega

end Ternary.Aracari
