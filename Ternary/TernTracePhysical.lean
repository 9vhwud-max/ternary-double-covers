import Ternary.TernTraceLines

/-! All line-even fields are visible on every exact double cover. -/
namespace Ternary.TernTrace
open Cycle Lift
set_option maxHeartbeats 11590000
set_option maxRecDepth 11596

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
open TernTest (pairs)
theorem split (w : Win n) :
    (∃ x, ∀ X : Set n, read X w=X x) ∨ (∀ X : Set n, Even X → read X w=false) := by
  induction n with
  | zero => exact Or.inl ⟨IbisWide.origin,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | none =>
      right
      intro X u
      rw [IbisSettle.star,first u,TernMeasure.blank]
    | some a =>
      rcases ih w with ⟨x,h⟩|h
      · exact Or.inl ⟨grow a x,fun X => h (IbisLift.part X a)⟩
      exact Or.inr fun _ u => h _ (part u a)

theorem darkPoint (h : Double L) (d : Dark L w) (x : Pt n)
    (q : ∀ X : Set n, read X w=X x) : False := by
  have u : tally L (point x)=0 := by
    clear h
    induction L with
    | nil => rfl
    | cons b L ih =>
      have a := d b (by simp)
      rw [q] at a
      have t : hit b (point x)≠1 := fun e => Bool.false_ne_true (a.symm.trans (IbisBound.test.mpr e))
      have g := TernWave.modTwo b x
      change hit b (point x)+tally L (point x)=0
      rw [ih (fun b e => d b (by simp [e]))]
      omega
  rw [h] at u
  contradiction

theorem anyField (h : Double L) (p : Even X) : Visible L X := by
  intro w d
  rcases split w with ⟨x,q⟩|q
  · exact False.elim (darkPoint h d x q)
  exact q X p

end Ternary.TernTrace
