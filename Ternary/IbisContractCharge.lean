import Ternary.IbisContractAppend

/-! Regions odd in a larger list cost only the parity weight of an omitted list. -/
namespace Ternary.IbisContract
open Cycle Lift
set_option maxHeartbeats 11160000
set_option maxRecDepth 11166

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
open IbisCases (site scope Picks)
open IbisPoint (price Test Selection)
open IbisSum (meets keep)
def weight (L : List (Box n)) :=
  IbisWide.E (shade L)+IbisWide.O (shade L)

theorem sub (L M : List (Box n)) : weight (L++M)≤weight L+weight M := by
  unfold weight
  rw [append]
  have p : IbisWide.E (IbisSlice.add (shade L) (shade M))≤
      IbisWide.E (shade L)+IbisWide.E (shade M) := IbisParity.sub _ _ _
  have q : IbisWide.O (IbisSlice.add (shade L) (shade M))≤
      IbisWide.O (shade L)+IbisWide.O (shade M) := IbisParity.sub _ _ _
  omega

theorem rate (h : Incl X (shade (L++M))) :
    2^n*dim X≤price L X*2^n+weight M := by
  have q : Incl X (shade (keep L X++M)) := by
    intro x t
    have v := h x t
    rw [append] at v ⊢
    simp only [IbisSlice.add,shade,IbisSum.tallyEq L t]
    exact v
  have p := Nat.mul_le_mul_left (2^n) (IbisTilt.dimMono q)
  have c : 2^n*dim (shade (keep L X++M))≤weight (keep L X++M) := IbisStrict.total _
  rw [IbisSum.exactPrice]
  exact Nat.le_trans p (Nat.le_trans c (Nat.le_trans (sub _ _)
    (Nat.add_le_add (IbisWhole.total _) (Nat.le_refl _))))

end Ternary.IbisContract
