import Ternary.HemlockSpanLinear

/-! Input and output dimensions drop on the same steps. -/
namespace Ternary.HemlockSpan
open Cycle Lift
set_option maxHeartbeats 13300000
set_option maxRecDepth 13306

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
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
open HemlockTheta (extra Hidden)
open HemlockLoose (Lifted)
variable {U V : Band n → Prop} {J : Band n → Band n} {φ : Band n → Bool}
open HemlockCount (size)
open HemlockDegree (arena Act Active stop)
open HemlockLight (drop)
variable {z : Win n}
open HemlockFlow (scalar)
open HemlockWing (Inside Relations)
open HemlockClock (Live)
theorem step (J : Band n → Band n) (A : List (Win n)) (w : Win n) :
    Blanked J (w::A)=stop (Blanked J A) (fun F => J F w) := by
  funext F
  apply propext
  constructor
  · intro t
    exact ⟨(fun z h => t z (List.mem_cons_of_mem _ h)),t w (by simp)⟩
  rintro ⟨p,t⟩ x h
  rcases List.mem_cons.mp h with rfl|q
  · exact t
  exact p _ q

theorem live (a : Live (Outputs J) A w) (p : Additive J) :
    size (Blanked J A)=size (Blanked J (w::A))+1 := by
  obtain ⟨_,⟨⟨F,rfl⟩,t⟩,k⟩ := a
  rw [step]
  apply HemlockLight.drop (blank p _)
  · exact fun G H => congrFun (p G H) w
  exact ⟨F,t,k⟩

theorem inactive (a : ¬Live (Outputs J) A w) :
    Blanked J (w::A)=Blanked J A := by
  funext F
  apply propext
  rw [step]
  refine ⟨fun p => p.1,fun t => ⟨t,?_⟩⟩
  change J F w=false
  cases q : J F w with
  | false => rfl
  | true => exact False.elim (a ⟨_,⟨⟨F,rfl⟩,t⟩,q⟩)

end Ternary.HemlockSpan
