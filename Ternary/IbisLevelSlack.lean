import Ternary.IbisTotalPrice

/-! Charge savings on every positive-dimensional subregion simultaneously. -/
namespace Ternary.IbisLevel
open Cycle Lift
set_option maxHeartbeats 11190000
set_option maxRecDepth 11196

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
open IbisContract (weight)
open TracePoint (pair point)
variable {R Q D : List (Box n)}
open IbisTotal (Inevitable)
def Reserve (X : Set n) (L : List (Box n)) (d : Nat) :=
  ∀ Y, Incl Y X → 0<dim Y → dim Y+d≤price L Y

theorem gain (h : Incl X (shade L)) (p : L.Perm (M++R))
    (v : Inevitable X R) (z : d+weight R/2^n≤R.length) : Reserve X L d := by
  intro Y u q
  have t := IbisTilt.trans u h
  rw [IbisContract.same p] at t
  have b := IbisMixture.budget t
  rw [IbisContract.contact p,IbisTotal.fullCost v u q]
  omega

theorem ordinary (h : Incl X (shade L)) (v : TraceStar.Loose L) : Reserve X L 1 := by
  intro Y u q
  have p := IbisTilt.trans u h
  have a := IbisSum.localOdd p
  have t := IbisTilt.dimMono a
  have c : IbisNonzero.Live (shade (keep L Y)) := by
    intro e
    rw [e] at t
    have m : dim (IbisPrice.nil n)=0 := by
      rw [dim,show comp (IbisPrice.nil n)=full n from rfl,IbisPrice.whole,Nat.sub_self]
    omega
  have f : TraceStar.Loose (keep L Y) :=
    fun b k => v b (List.mem_filter.mp k).1
  rw [IbisSum.exactPrice]
  exact Nat.le_trans (Nat.succ_le_succ t) (IbisProjection.strict c f)

end Ternary.IbisLevel
