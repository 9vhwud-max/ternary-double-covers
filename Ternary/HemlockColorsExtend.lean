import Ternary.HemlockColorsCount

/-! Interpolation for every sequence of gates. -/
namespace Ternary.HemlockColors
open Cycle Lift
set_option maxHeartbeats 13140000
set_option maxRecDepth 13146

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
theorem interpolate (D : Gates n) (F : Band n) :
    ∃ G, Closed D G ∧ Matches (pivots n) G F := by
  induction n with
  | zero => exact ⟨F,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,D⟩ := D
    obtain ⟨H,h,m⟩ := ih D (left g F)
    obtain ⟨K,k,r⟩ := ih D (right g F)
    refine ⟨_,HemlockPeak.assemble g D (row F (some 0)) h k,?_⟩
    intro w t
    simp only [pivots,List.mem_append] at t
    have a : ∀ x y : Bool, (x ^^ (x ^^ y))=y := by decide
    rcases t with (t|t)|t
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp t
      rfl
    · obtain ⟨x,e,rfl⟩ := List.mem_map.mp t
      change ((g.l && row F (some 0) x) ^^ H x)=row F (some 1) x
      rw [m x e]
      exact a _ _
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp t
    change ((g.r && row F (some 0) x) ^^ K x)=row F (some 2) x
    rw [r x e]
    exact a _ _

end Ternary.HemlockColors
