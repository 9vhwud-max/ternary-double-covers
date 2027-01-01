import Ternary.HemlockLeafCheck

/-! A reading vanishing on the joint kernel is a combination of the tests. -/
namespace Ternary.HemlockLeaf
open Cycle Lift
set_option maxHeartbeats 13260000
set_option maxRecDepth 13266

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
theorem span (u : Linear U) (p : Act φ)
    (z : ∀ G, U G → Null A G → φ G=false) :
    ∃ H, Inside A H ∧ ∀ G, U G → scalar H G=φ G := by
  induction A generalizing φ with
  | nil =>
    refine ⟨vac n,fun _ e => by contradiction,?_⟩
    intro G g
    rw [HemlockFlow.blank,z G g (by intro _ e; cases e)]
  | cons w A ih =>
    by_cases a : ∃ F, U F ∧ Null A F ∧ F w=true
    · obtain ⟨F,f,h,q⟩ := a
      let ψ := fun G : Band n => φ G ^^ (φ F && G w)
      have t : Act ψ := by
        intro H K
        unfold ψ
        rw [p]
        exact (show ∀ b c d e f : Bool, ((b ^^ c) ^^ (d && (e ^^ f)))=
          ((b ^^ (d && e)) ^^ (c ^^ (d && f))) by decide) _ _ _ _ _
      obtain ⟨H,s,r⟩ := ih t (modify u p z f h q)
      cases v : φ F with
      | false =>
        refine ⟨H,HemlockWing.shift s w,?_⟩
        intro G g; simp [r G g,ψ,v]
      | true =>
        refine ⟨_,HemlockWing.add (HemlockWing.shift s w) (HemlockWing.single A w),?_⟩
        intro G g
        rw [HemlockFlow.add,HemlockFlow.point,r G g]
        unfold ψ
        rw [v]
        cases φ G <;> cases G w <;> rfl
    have e : ∀ G, U G → Null A G → φ G=false := by
      intro G g h
      apply z G g
      intro x s
      rcases List.mem_cons.mp s with rfl|k
      · cases v : G x with
        | false => rfl
        | true => exact False.elim (a ⟨G,g,h,v⟩)
      exact h _ k
    obtain ⟨H,s,r⟩ := ih p e
    exact ⟨H,HemlockWing.shift s w,r⟩

end Ternary.HemlockLeaf
