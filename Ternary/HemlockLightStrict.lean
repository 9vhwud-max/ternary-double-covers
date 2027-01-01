import Ternary.HemlockLightCut

/-! Exact loss for every active scalar check. -/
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
theorem clear (u : Linear U) (p : Act φ) (a : Active U φ)
    (r : Free (stop U φ) A) :
    ∃ F, U F ∧ φ F=true ∧ Null A F := by
  induction A with
  | nil =>
    obtain ⟨F,h,t⟩ := a
    exact ⟨F,h,t,by intro _ e; cases e⟩
  | cons x A ih =>
    obtain ⟨⟨G,⟨g,s⟩,k,t⟩,l⟩ := r
    obtain ⟨F,f,q,z⟩ := ih l
    cases e : F x with
    | false =>
      exact ⟨F,f,q,by intro y h; rcases List.mem_cons.mp h with rfl|v; exact e;exact z _ v⟩
    | true =>
      refine ⟨_,u f g,by rw [p,q,s];rfl,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl|v
      · simp [e,k]
      simp [z y v,t y v]

theorem drop (u : Linear U) (p : Act φ) (a : Active U φ) :
    size U = size (stop U φ)+1 := by
  obtain ⟨A,r,_,e⟩ := HemlockCount.exactSize (stop U φ)
  obtain ⟨F,f,k,t⟩ := clear u p a r
  have l : ∃ x, F x=true := by
    apply Classical.byContradiction
    intro h
    have b : (fun x => F x ^^ F x) = F := by
      funext x
      cases m : F x with
      | false => rfl
      | true => exact False.elim (h ⟨x,m⟩)
    have s := p F F
    rw [b,k] at s; contradiction
  obtain ⟨x,j⟩ := l
  have v : Free U (x::A) :=
    ⟨⟨F,f,j,t⟩,HemlockFixed.weaken (fun _ h => h.1) r⟩
  exact Nat.le_antisymm (upper u p)
    (by rw [←e]; exact HemlockCount.upper u v)

end Ternary.HemlockLight
