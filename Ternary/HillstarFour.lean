import Ternary.HillstarThree
import Ternary.Four

/-! Three joint rank bounds on the twelve restrictions, and the undiscounted floor. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

theorem first4 {A U : List (Box 4)} (h : Mixed A U) :
    18 ≤ 3*C A 0 + 3*C A 1 + 2*C A 2 + (6*C U 0 + 3*C U 1) := by
  have y := twolayers h
  simp only [Nat.reduceAdd,Nat.reduceMul] at y
  omega

theorem second4 {A U : List (Box 4)} (h : Mixed A U) :
    270 ≤ 15*C A 0 + 21*C A 1 + 24*C A 2 + 18*C A 3 +
      (30*C U 0 + 30*C U 1 + 20*C U 2) := by
  have y := mix_lo h (fun B => 15*C B 0+18*C B 1+12*C B 2)
    (fun B => 30*C B 0+20*C B 1) 90 (fun _ _ h' => tariff h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem third4 {A U : List (Box 4)} (h : Mixed A U) :
    C A 3+8*C A 4+(6*C U 3+48*C U 4) ≤ 72 := by
  have y := mix_hi h (fun B => C B 3) (fun B => 6*C B 3) 6 (fun _ _ h' => cap3 h')
  simp only [Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem large4 {A U : List (Box 4)} (h : Mixed A U) :
    21 ≤ A.length+2*U.length := by
  have y := Ternary.four (expand h)
  simp only [List.length_append] at y
  omega

end Ternary.Hillstar
