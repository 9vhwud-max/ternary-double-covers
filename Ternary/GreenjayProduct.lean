import Ternary.GoldjayStrict

/-! Signed products with two designated coordinates. -/
namespace Ternary.Greenjay
open Cycle Lift
set_option maxHeartbeats 7170000
set_option maxRecDepth 7176

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}

/-- A product of signed factors, indexed by the ambient coordinates. -/
def mulAll : {n : Nat} → (Fin n → Int) → Int
  | 0,_ => 1
  | _+1,v => v 0 * mulAll (cut v)

theorem insert_factor (v : Fin d → Int) (i : Fin d) (a : Int) :
    mulAll (put v i a)=a*mulAll (put v i 1) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have t (c : Int) : cut (put v 0 c)=cut v := by
        funext j
        exact other v c (Fin.succ_ne_zero j)
      simp only [mulAll,self,t,Int.one_mul]
    | succ j =>
      have t (c : Int) : cut (put v j.succ c)=put (cut v) j c := by
        funext l
        simp [cut,put]
      have e (c : Int) : put v j.succ c 0=v 0 := other v c (Ne.symm (Fin.succ_ne_zero j))
      rw [mulAll,mulAll,t,t,e,e,ih,Int.mul_left_comm]

theorem has_zero (v : Fin d → Int) (i : Fin d) (h : v i=0) : mulAll v=0 := by
  have m := insert_factor v i (v i)
  rw [same,h,Int.zero_mul] at m
  exact m

def rest (i j : Fin d) (v : Fin d → Int) : Int :=
  mulAll (put (put v j 1) i 1)

theorem two_factors (v : Fin d → Int) {i j : Fin d} (h : i≠j) (a b : Int) :
    mulAll (put (put v j b) i a)=a*b*rest i j v := by
  rw [insert_factor,swap v (Ne.symm h),insert_factor,swap v h,←Int.mul_assoc]
  rfl

theorem rest_eq {v w : Fin d → Int} {i j : Fin d}
    (h : ∀ l, l≠i → l≠j → v l=w l) : rest i j v=rest i j w := by
  apply congrArg mulAll
  funext l
  by_cases a : l=i
  · simp [a,self]
  by_cases b : l=j
  · simp [put,b,Ne.symm (show i≠j from fun e => a (b.trans e.symm))]
  simp [put,a,b,h l a b]

end Ternary.Greenjay
