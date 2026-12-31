import Ternary.TraceRootedPrune

/-! The relative comparison principle and adjoining a forest. -/
namespace Ternary.TraceRooted
open Cycle Lift
set_option maxHeartbeats 10610000
set_option maxRecDepth 10616

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceDefect (value)
open TraceLabel (Allowed)
open TraceBasis (site)
variable {u : ι → Bool} {Y Z : List (Pt n)}
open TraceGraph (Reach Flat)
open TracePathway (Space mark)
open TraceReach (Forest Fresh)
open TraceForest (Sample Resolves)
def Basis (w : ι → Pt n) (Y D : List (Pt n)) :=
  Sample w Y D ∧ Free Even D ∧ Resolves w Y D

theorem freshStep (d : Thin w) (h : All L) (a : Basis w Y D) (p : Forest w Y B) :
    Basis w (B++Y) (B++D) := by
  obtain ⟨s,f,t⟩ := a
  have m := extendRead s t B
  exact ⟨m.1,(TraceForest.forest d h s t).mpr ⟨p,f⟩,m.2⟩

theorem localCompare {α : Type} {U : (α → Bool) → Prop} {A C : List α}
    (p : Linear U) (v : Free U A) (r : TraceLone.Spans U C A) : A.length≤C.length := by
  induction C generalizing U A with
  | nil =>
    cases A with
    | nil => exact Nat.le_refl _
    | cons y A =>
      obtain ⟨⟨f,s,h,_⟩,_⟩ := v
      have k := r f s (by intro _ a; simp at a) y (by simp)
      rw [k] at h
      contradiction
  | cons x C ih =>
    obtain ⟨A',q,a,l⟩ := TraceField.loss p v x
    refine Nat.le_trans l (Nat.succ_le_succ (ih (TraceList.reduced p x) q ?_))
    rintro f ⟨s,b⟩ m z g
    refine r f s ?_ z (a z g)
    intro y e
    rcases List.mem_cons.mp e with h|h
    · rw [h,b]
    exact m y h

theorem compare (a : Sample w Y B) (f : Free Even B) (t : Resolves w Y D) :
    B.length≤D.length :=
  localCompare (TraceCode.linear n) f fun _ p q =>
    TraceForest.back a (TraceForest.front t p q)

end Ternary.TraceRooted
