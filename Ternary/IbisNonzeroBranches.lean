import Ternary.IbisNonzeroLive

/-! A lone nonempty slice is also the parity projection. -/
namespace Ternary.IbisNonzero
open Cycle Lift
set_option maxHeartbeats 10920000
set_option maxRecDepth 10926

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
theorem split (v : Live P) :
    (Live (part P 0) ∧ trace P=part P 0) ∨
    (Live (part P 1) ∧ trace P=part P 1) ∨
    (Live (part P 2) ∧ trace P=part P 2) ∨
    (Live (part P 0) ∧ Live (part P 1)) ∨
    (Live (part P 0) ∧ Live (part P 2)) ∨
    (Live (part P 1) ∧ Live (part P 2)) := by
  have t := slice v
  by_cases a : Live (part P 0)
  · by_cases b : Live (part P 1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b⟩)))
    by_cases c : Live (part P 2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,c⟩))))
    refine Or.inl ⟨a,?_⟩
    funext x
    rw [trace,dead b,dead c]
    simp [IbisPrice.nil]
  right
  by_cases b : Live (part P 1)
  · by_cases c : Live (part P 2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b,c⟩)))
    refine Or.inl ⟨b,?_⟩
    funext x
    rw [trace,dead a,dead c]
    simp [IbisPrice.nil]
  refine Or.inr (Or.inl ⟨((t.resolve_left a).resolve_left b),?_⟩)
  funext x
  rw [trace,dead a,dead b]
  simp [IbisPrice.nil]

end Ternary.IbisNonzero
