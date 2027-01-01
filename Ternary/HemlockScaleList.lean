import Ternary.HemlockKernSpace

/-! Testing the generators is equivalent to testing their span. -/
namespace Ternary.HemlockScale
open Cycle Lift
set_option maxHeartbeats 12950000
set_option maxRecDepth 12956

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
def Check (L : List (Box n)) (A : List (Pt n)) (F : Set n) :=
  ∀ b ∈ L, dot A F (sig b)=false

theorem extendsTo (p : Check L A F) (t : code L G) : dot A F G=false := by
  induction L generalizing G with
  | nil =>
    change G=IbisPrice.nil n at t
    subst G
    exact HemlockRead.apart A (fun _ _ => rfl)
  | cons b L ih =>
    obtain ⟨H,h,r⟩ := t
    have e := ih (fun g u => p g (List.mem_cons_of_mem _ u)) h
    rcases r with rfl|rfl
    · exact e
    unfold add
    rw [HemlockRead.right,p b (by simp),e]; rfl

theorem iffTest : silent U (code L) A F ↔ U F ∧ Check L A F :=
  ⟨fun p => ⟨p.1,fun _ t => p.2 _ (HemlockKern.basic t)⟩,
   fun p => ⟨p.1,fun _ t => extendsTo p.2 t⟩⟩

end Ternary.HemlockScale
