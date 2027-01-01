import Ternary.HemlockFixedOptimal

/-! Erasing an arbitrary list of readings. -/
namespace Ternary.HemlockFixed
open Cycle Lift
set_option maxHeartbeats 13160000
set_option maxRecDepth 13166

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
def restrict (U : Band n → Prop) (A : List (Win n)) (F : Band n) :=
  U F ∧ Null A F

theorem weaken {U V : Band n → Prop} (p : ∀ F, U F → V F)
    (q : Free U A) : Free V A := by
  induction A with
  | nil => exact True.intro
  | cons x A ih =>
    obtain ⟨⟨F,f,h,t⟩,l⟩ := q
    exact ⟨⟨F,p _ f,h,t⟩,ih l⟩

theorem trim {U : Band n → Prop} (u : Linear U) (p : Free U A) (B : List (Win n)) :
    ∃ C, Free (restrict U B) C ∧ (∀ w∈C, w∈A) ∧ A.length≤C.length+B.length := by
  induction B generalizing A U with
  | nil =>
    exact ⟨A,weaken (fun _ h => ⟨h,by intro _ t; cases t⟩) p,fun _ e => e,Nat.le_refl _⟩
  | cons w B ih =>
    obtain ⟨R,r,t,b⟩ := TraceField.loss u p w
    obtain ⟨C,c,v,j⟩ := ih (TraceList.reduced u w) r
    refine ⟨C,weaken ?_ c,fun z e => t z (v z e),?_⟩
    · rintro F ⟨⟨h,f⟩,k⟩
      refine ⟨h,?_⟩
      intro z e
      rcases List.mem_cons.mp e with rfl|a
      · exact f
      exact k _ a
    rw [List.length_cons]; omega

end Ternary.HemlockFixed
