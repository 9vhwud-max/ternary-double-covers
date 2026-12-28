import Ternary.WoodhenEscape

/-! The improved three- and four-axis prices. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

/-- The ordinary-square coefficient drops from eight to six.
Masks of rank two and above do not enter either inequality. -/
theorem price3 {S M : List (Box 3)} (h : Mixed S M) :
    54 ≤ 9*C S 0+10*C S 1+6*C S 2 + (18*C M 0 + 12*C M 1) := by
  have z := sparse h
  have f := escape h
  have g := triangle h
  have t := twolayers h
  have v := mass3 h
  unfold cost at z f
  simp only [Nat.reduceAdd,Nat.reduceMul] at z f t
  have low : 3*C S 0 + 2*C S 1+6*C M 0=6 ∨
      3*C S 0+2*C S 1+6*C M 0=10 ∨ 14 ≤ 3*C S 0+2*C S 1+6*C M 0 := by
    have := congruence h
    omega
  rcases low with l|l|l
  · have := z l
    by_cases a : C S 1=0 <;> omega
  · have := f l
    by_cases a : C S 1=2 <;> omega
  · omega

theorem price4 {S M : List (Box 4)} (h : Mixed S M) :
    12 ≤ 2*C S 0+2*C S 1+C S 2 + (4*C M 0 + 2*C M 1) := by
  have z := sparse h
  have f := escape h
  have g := triangle h
  have t := twolayers h
  have v := mass4 h
  unfold cost at z f
  simp only [Nat.reduceAdd,Nat.reduceMul] at z f t
  have low : 3*C S 0 + 2*C S 1+6*C M 0=6 ∨
      3*C S 0+2*C S 1+6*C M 0=10 ∨ 14 ≤ 3*C S 0+2*C S 1+6*C M 0 := by
    have := congruence h
    omega
  rcases low with l|l|l
  · have := z l
    by_cases a : C S 1=0 <;> omega
  · have := f l
    by_cases a : C S 1=2 <;> omega
  · omega

end Ternary.Woodhen
