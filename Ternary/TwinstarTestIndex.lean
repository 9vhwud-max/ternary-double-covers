import Ternary.TwinstarPairBill

/-! Keeping the two letters separate in a projected list of representatives. -/
namespace Ternary.TwinstarTest
open Cycle Lift
set_option maxHeartbeats 11870000
set_option maxRecDepth 11876

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open TwinstarLayer (cylinder drop)
open TwinstarRaise (raiseBox raise)
open TwinstarPair (TwinTest)
def Routed (U : List (Pt (n+1))) (A B : List (Pt n)) :=
  ∀ z ∈ U, (z 0=0 ∧ rest z∈A) ∨ (z 0=1 ∧ rest z∈B)

theorem left {z : Pt (n+1)} (u : Routed U A B) (h : z 0=0) :
    Routed (z::U) (rest z::A) B := by
  intro t p
  rcases List.mem_cons.mp p with rfl|p
  · exact Or.inl ⟨h,List.mem_cons_self⟩
  rcases u _ p with ⟨a,b⟩|v
  · exact Or.inl ⟨a,List.mem_cons_of_mem _ b⟩
  exact Or.inr v

theorem right {z : Pt (n+1)} (u : Routed U A B) (h : z 0=1) :
    Routed (z::U) A (rest z::B) := by
  intro t p
  rcases List.mem_cons.mp p with rfl|p
  · exact Or.inr ⟨h,List.mem_cons_self⟩
  rcases u _ p with v|⟨a,b⟩
  · exact Or.inl v
  exact Or.inr ⟨a,List.mem_cons_of_mem _ b⟩

end Ternary.TwinstarTest
