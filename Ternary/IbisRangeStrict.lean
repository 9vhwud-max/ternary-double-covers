import Ternary.IbisRangeComplete

/-! One extra unit when all three slices have deficient rank. -/
namespace Ternary.IbisRange
open Cycle Lift
set_option maxHeartbeats 10840000
set_option maxRecDepth 10846

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
theorem strict (h : trace P=full n)
    (u : rank (part P 0)<2^n) (v : rank (part P 1)<2^n) (t : rank (part P 2)<2^n) :
    rank (part P 0)+rank (part P 1)+rank (part P 2)+2^n+1≤2*rank P := by
  obtain ⟨a,b,c⟩ := forced h u v t
  obtain ⟨x,y,z⟩ := IbisThree.prices P
  omega

theorem alternative (h : trace P=full n) :
    rank (part P 0)=2^n ∨ rank (part P 1)=2^n ∨ rank (part P 2)=2^n ∨
    rank (part P 0)+rank (part P 1)+rank (part P 2)+2^n+1≤2*rank P := by
  have z := IbisPrice.cap (part P 0)
  have x := IbisPrice.cap (part P 1)
  have y := IbisPrice.cap (part P 2)
  by_cases a : rank (part P 0)=2^n
  · exact Or.inl a
  by_cases b : rank (part P 1)=2^n
  · exact Or.inr (Or.inl b)
  by_cases c : rank (part P 2)=2^n
  · exact Or.inr (Or.inr (Or.inl c))
  exact Or.inr (Or.inr (Or.inr (strict h (by omega) (by omega) (by omega))))

end Ternary.IbisRange
