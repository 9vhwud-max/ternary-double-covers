import Ternary.HemlockLiftedPrimitive

/-! Disjoint tagged tails on the window cube. -/
namespace Ternary.HemlockStart
open Cycle Lift
set_option maxHeartbeats 13130000
set_option maxRecDepth 13136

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
theorem pure (a : Letter) (h : A.Nodup) : (front a A).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h
  intro x y p e
  exact p (congrArg (fun z : Win (n+1) => z.2) e)

theorem apart {a b : Letter} (p : a≠b) (A B : List (Win n)) :
    ∀ x∈front a A, ∀ y∈front b B, x≠y := by
  intro x s y t e
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp s
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp t
  exact p (congrArg (fun z : Win (n+1) => z.1) e)

theorem triple (a b c : Letter) (s : a≠b) (t : a≠c) (u : b≠c)
    (f : A.Nodup) (h : B.Nodup) (k : C.Nodup) :
    (front a A ++ front b B ++ front c C).Nodup := by
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨pure a f,pure b h,apart s _ _⟩,pure c k,?_⟩
  intro x e
  rcases List.mem_append.mp e with p|p
  · exact apart t _ _ _ p
  exact apart u _ _ _ p

end Ternary.HemlockStart
