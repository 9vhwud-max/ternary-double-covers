import Ternary.IbisLayersEven

/-! Handling every possible set of full layers. -/
namespace Ternary.IbisProper
open Cycle Lift
set_option maxHeartbeats 10970000
set_option maxRecDepth 10976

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
open IbisLimit (Prices)
theorem even (p : Prices (part P 0)) (q : Prices (part P 1)) (r : Prices (part P 2))
    (t : Prices (trace P)) (u : P≠full (n+1)) :
    2*E P≤2^(n+1)*rank P := by
  by_cases v : rank P=2^(n+1)
  · rw [v]
    exact IbisMinimum.proper u
  have k := Nat.lt_of_le_of_ne (IbisPrice.cap _) v
  by_cases h : part P 0=full n ∨ part P 1=full n ∨ part P 2=full n
  · exact IbisLayers.exceptional p q r k h
  exact IbisJoint.normal p q r t (fun e => h (Or.inl e))
    (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr e)))

theorem step (ih : ∀ X : Set n, Prices X) (P : Set (n+1)) : Prices P :=
  ⟨IbisJoint.odd (ih _) (ih _) (ih _) (ih _),even (ih _) (ih _) (ih _) (ih _)⟩

end Ternary.IbisProper
