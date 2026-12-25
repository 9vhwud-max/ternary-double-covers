import Ternary.CanaryLift

/-! Pool the remainders of the point counts in all eighteen cuts. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
open Sora Myrtle Hazel Ibis Petrel

variable {A : List (Box 6)} {B : List (Box 5)}

/-- Number of groups of six, rounding up. -/
def groups (B : List (Box 5)) := (C B 0+5)/6

theorem room (B : List (Box 5)) : C B 0≤6*groups B := by
  unfold groups; omega

theorem rounded (h : Double B) :
    72+18*groups B≤2*Petrel.price B+15*C B 0+12*weak B := by
  have t := mod32 h
  unfold groups
  by_cases z : C B 0=0
  · have := (Petrel.free h z).1; omega
  by_cases a : C B 0=2
  · have := (low_two h a).1; omega
  by_cases b : C B 0=4
  · have := (low_four h b).1; omega
  omega

theorem capacity (A : List (Box 6)) :
    6*C A 0+2*C A 1≤6*sumCuts groups A := by
  have q : sumCuts (fun B => C B 0) A≤sumCuts (fun B => 6*groups B) A := by
    unfold sumCuts; apply sumI_mono; intro i
    have u (v) := room (restrictList A i v)
    have := u 0; have := u 1; have := u 2
    simp only [sum3]; omega
  have g : sumCuts (fun B => C B 0) A=6*C A 0+2*C A 1 := all_axes A 0
  rw [g, cut_mul] at q
  exact q

theorem carry (h : Double A) :
    648+9*((C A 1+2)/3) ≤
      36*C A 0+35*C A 1+28*C A 2+18*C A 3+6*sumCuts weak A := by
  have q : sumCuts (fun B => 72+18*groups B) A ≤
      sumCuts (fun B => 2*Petrel.price B+15*C B 0+12*weak B) A := by
    unfold sumCuts; apply sumI_mono; intro i
    have u (v) := rounded (restrict_double h i v)
    have := u 0; have := u 1; have := u 2
    simp only [sum3]; omega
  have g : sumCuts (fun B => C B 0) A=6*C A 0+2*C A 1 := all_axes A 0
  rw [cut_add,const_sum,cut_mul,cut_add,cut_add,cut_mul,cut_mul,cut_mul,g,(rates h).1] at q
  have := capacity A
  omega

end Ternary.Drake
