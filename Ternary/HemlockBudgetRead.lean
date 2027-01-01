import Ternary.HemlockPaymentWitness

/-! Recovering triangular witnesses on a rainbow line. -/
namespace Ternary.HemlockBudget
open Cycle Lift
set_option maxHeartbeats 13030000
set_option maxRecDepth 13036

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
open TracePoint (point)
open IbisBound (sig)
open IbisSlice (add)
open IbisWhole (shade)
open IbisPoint (price)
open IbisSum (keep meets)
open TernShift (Paired)
variable {L M R : List (Box n)} {b g : Box n}
open HemlockKern (code load)
open HemlockScale (Check)
open HemlockForce (Residual)
open TraceLine (set)
variable {t u : Fin n} {a b c : Fin 3}
open HemlockCode (red rainbow oddAt)
open HemlockPayment (Balanced)
theorem choose (v : Fin 3 → Bool) (e : (v 0 || v 1 || v 2)=true) :
    ∃ a, v a=true := by
  simp only [Bool.or_eq_true] at e
  rcases e with (q|q)|q
  · exact ⟨0,q⟩
  · exact ⟨1,q⟩
  · exact ⟨2,q⟩

theorem hit (h : rainbow F G x t=true) :
    ∃ a b, F (set x t a)=true ∧ F (set x t b)=false ∧ G (set x t b)=true := by
  unfold rainbow HemlockCode.three at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨a,e⟩ := choose (fun i => red F G (set x t i)) h.1.1
  obtain ⟨b,w⟩ := choose (fun i => red G F (set x t i)) h.1.2
  simp [red,cap,comp] at e w
  exact ⟨a,b,e.1,w.2,w.1⟩

end Ternary.HemlockBudget
