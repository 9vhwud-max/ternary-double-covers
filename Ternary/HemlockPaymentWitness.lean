import Ternary.HemlockPaymentParity

/-! A balanced rainbow for every mask if the bound fails. -/
namespace Ternary.HemlockPayment
open Cycle Lift
set_option maxHeartbeats 13020000
set_option maxRecDepth 13026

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
theorem together : Balanced L A F G ↔ Check L A F ∧ Check L A G := by
  have agree : ∀ a b : Bool, ((a ^^ b)=b) ↔ a=false := by decide
  unfold Balanced
  simp only [difference F G,other F G]
  unfold IbisSlice.add
  simp only [HemlockRead.add,agree]
  exact ⟨fun h => ⟨fun b t => (h b t).1,fun b t => (h b t).2⟩,
    fun h b t => ⟨h.1 b t,h.2 b t⟩⟩

theorem realize (h : Double L) (s : L.length < 2^n) (A : List (Pt n)) :
    ∃ F G, Even F ∧ Even G ∧ Balanced L A F G ∧
      ∃ x t, rainbow F G x t=true := by
  obtain ⟨F,G,p,q,e⟩ := HemlockShadow.pair h s A
  exact ⟨F,G,p.1,q.1,together.mpr ⟨p.2,q.2⟩,HemlockCode.existsLine p.1 q.1 e⟩

end Ternary.HemlockPayment
