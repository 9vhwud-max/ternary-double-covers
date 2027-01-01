import Ternary.HemlockDegreeChannels

/-! At most one dimension is lost by one scalar check. -/
namespace Ternary.HemlockLight
open Cycle Lift
set_option maxHeartbeats 13230000
set_option maxRecDepth 13236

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
theorem upper (u : Linear U) (p : Act φ) : size U ≤ size (stop U φ)+1 := by
  obtain ⟨A,_,s,a⟩ := HemlockCount.exactSize (stop U φ)
  rw [←a]
  by_cases h : Total U A
  · exact Nat.le_trans (HemlockCount.lower u h) (Nat.le_succ _)
  have b : ∃ F, U F ∧ Null A F ∧ ∃ x, F x=true := by
    apply Classical.byContradiction
    intro t
    apply h
    intro F f q x
    cases g : F x with
    | false => rfl
    | true => exact False.elim (t ⟨F,f,q,x,g⟩)
  obtain ⟨F,f,q,x,g⟩ := b
  have e : φ F=true := by
    cases c : φ F with
    | false => have r := s _ ⟨f,c⟩ q x; rw [r] at g; contradiction
    | true => rfl
  apply HemlockCount.lower (A:=x::A) u
  intro G h t
  have l : Null A G := fun i m => t i (List.mem_cons_of_mem _ m)
  cases j : φ G with
  | false => exact s _ ⟨h,j⟩ l
  | true =>
    have b : stop U φ (fun z => F z ^^ G z) := ⟨u f h,by rw [p,e,j];rfl⟩
    have v := s _ b (fun z i => by simp [q z i,l z i]) x
    change (F x ^^ G x)=false at v
    rw [g,t x (by simp)] at v; contradiction

end Ternary.HemlockLight
