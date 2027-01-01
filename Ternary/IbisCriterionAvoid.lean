import Ternary.IbisCriterionGate

/-! All failing tail cuts can be avoided by the same actual point. -/
namespace Ternary.IbisCriterion
open Cycle Lift
set_option maxHeartbeats 11090000
set_option maxRecDepth 11096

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
theorem collect (h : Gate Y (g::L) d) (b : Bad Y L d Z)
    (A : List (Pt n)) (u : ∀ x∈A, ∃ X, Bad Y L d X ∧ X x=true) :
    ∃ W, Bad Y L d W ∧ Within W A := by
  induction A with
  | nil => exact ⟨Z,b,by intro x t; contradiction⟩
  | cons x A ih =>
    obtain ⟨U,e,q⟩ := u x (by simp)
    obtain ⟨W,v,p⟩ := ih fun z t => u z (List.mem_cons_of_mem x t)
    refine ⟨cup U W,union h e v,?_⟩
    intro z t
    rcases List.mem_cons.mp t with rfl|k
    · exact IbisTilt.left U W z q
    exact IbisTilt.right U W z (p z k)

theorem avoids (h : Gate Y (g::L) d) (b : Bad Y L d Z) :
    ∃ x, sig g x=true ∧ ∀ X, Bad Y L d X → X x=false := by
  apply Classical.byContradiction
  intro t
  have f : ∀ x∈IbisRegion.points (sig g), ∃ X, Bad Y L d X ∧ X x=true := by
    intro x a
    apply Classical.byContradiction
    intro p
    apply t
    refine ⟨x,IbisRegion.mem.mp a,?_⟩
    intro X e
    cases r : X x with
    | false => rfl
    | true => exact False.elim (p ⟨X,e,r⟩)
  obtain ⟨W,u,j⟩ := collect h b _ f
  exact misses h u fun _ a => j _ (IbisRegion.mem.mpr a)

end Ternary.IbisCriterion
