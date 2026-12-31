import Ternary.IbisNonzeroBranches

/-! Minimum total and minimum even-star weights of a nonempty region. -/
namespace Ternary.IbisMinimum
open Cycle Lift
set_option maxHeartbeats 10930000
set_option maxRecDepth 10936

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
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
open IbisNonzero (Live)
theorem minimum (v : Live X) : 2^n≤E X+O X ∧ 2^n≤2*E X := by
  induction n with
  | zero =>
    obtain ⟨x,b⟩ := IbisNonzero.live.mp v
    rw [TraceRing.base x] at b
    change X IbisWide.origin=true at b
    rw [(IbisWide.base X).1,ite_eq_left b,(IbisWide.base X).2]
    decide
  | succ n ih =>
    rw [IbisWide.even,IbisWide.odd,Nat.pow_succ]
    rcases IbisNonzero.split v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · have t := ih a; rw [b]; omega
    · have t := ih a; rw [b]; omega
    · have t := ih a; rw [b]; omega
    · have t := ih a; have u := ih b; omega
    · have t := ih a; have u := ih b; omega
    · have t := ih a; have u := ih b; omega

end Ternary.IbisMinimum
