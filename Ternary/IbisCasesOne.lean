import Ternary.IbisCriterionAvoid

/-! Decide whether to skip the leading box or choose a point from it. -/
namespace Ternary.IbisCases
open Cycle Lift
set_option maxHeartbeats 11100000
set_option maxRecDepth 11106

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
open IbisCriterion (Gate Bad)
open Classical in
noncomputable def site (x : Pt n) : Set n := fun z => decide (z=x)

theorem atSite : site x y=true ↔ y=x := by simp [site]

theorem siteRank (x : Pt n) : rank (site x)≤1 := by
  apply IbisPrice.upper (A:=[x])
  intro f _ u y v
  rw [atSite.mp v]
  exact u x (by simp)

theorem single (h : Gate Y (g::L) d) :
    Gate Y L d ∨ ∃ x, sig g x=true ∧ Gate (cup Y (site x)) L d := by
  by_cases e : ∃ X, Bad Y L d X
  · obtain ⟨Z,b⟩ := e
    obtain ⟨x,q,v⟩ := IbisCriterion.avoids h b
    right
    refine ⟨x,q,?_⟩
    intro X u
    apply Nat.le_of_not_lt
    intro t
    have p := v X ⟨IbisTilt.trans (IbisTilt.left _ _) u,t⟩
    have k := u x (IbisOrder.test.mpr (Or.inr (atSite.mpr rfl)))
    rw [p] at k; contradiction
  exact Or.inl fun X t => Nat.le_of_not_lt fun a => e ⟨X,t,a⟩

end Ternary.IbisCases
