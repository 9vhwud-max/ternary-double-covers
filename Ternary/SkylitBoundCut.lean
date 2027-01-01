import Ternary.SkylitBoundReserve

/-! Positive loss is equivalent to a crossing occurrence. -/
namespace Ternary.SkylitBound
open Cycle Lift
set_option maxHeartbeats 11780000
set_option maxRecDepth 11786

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
open SkylitCore (core)
open SkylitSum (enclosed through)
open SkylitRegion (mass)
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
open SkylitPoint (volume)
open SkylitMass (share unit fee pick)
open SkylitSlots (marks)
open SkylitSide (budget outlay)
def Cross (L : List (Box n)) (X : Set n) :=
  ∃ b∈L, IbisSum.meets X b=true ∧ IbisSum.meets (comp X) b=true

theorem positive (e : Cross L X) : 0<loss L X := by
  unfold loss
  induction L with
  | nil =>
    obtain ⟨b,u,_⟩ := e
    contradiction
  | cons b L ih =>
    obtain ⟨g,t,p,u⟩ := e
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp t with h|h
    · subst g
      rw [margin,ite_eq_left p]
      obtain ⟨x,a,k⟩ := IbisSum.contact.mp u
      have z := SkylitAnchor.nonzero a k
      omega
    · have z := ih ⟨_,h,p,u⟩
      omega

theorem closed (t : ¬ Cross L X) : loss L X=0 := by
  unfold loss
  induction L with
  | nil => rfl
  | cons b L ih =>
    have g : ¬ Cross L X := by
      rintro ⟨q,h,e,k⟩
      exact t ⟨q,List.mem_cons_of_mem _ h,e,k⟩
    rw [List.map_cons,List.sum_cons,ih g,Nat.add_zero,margin]
    split
    next h =>
      apply SkylitAnchor.zero
      cases a : IbisSum.meets (comp X) b
      · rfl
      · exact False.elim (t ⟨b,by simp,h,a⟩)
    rfl

end Ternary.SkylitBound
