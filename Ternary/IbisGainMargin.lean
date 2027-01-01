import Ternary.IbisBalanceWorst

/-! An all-pair sublist gives a uniform reserve from its cancellation alone. -/
namespace Ternary.IbisGain
open Cycle Lift
set_option maxHeartbeats 11210000
set_option maxRecDepth 11216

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
open IbisLevel (Reserve)
theorem block (h : Incl X (shade L)) (p : L.Perm (Q++A.map pair)) :
    Reserve X L (A.length-weight (A.map pair)/2^n) := by
  have c := IbisMixture.ceiling (A.map pair)
  apply IbisLevel.gain h p (IbisTotal.universal _ _)
  rw [List.length_map] at c ⊢
  omega

theorem delete (h : Incl X (shade L)) (p : L.Perm (Q++A.map pair))
    (v : L.Perm (M++D)) (t : D.length+weight (A.map pair)/2^n≤A.length) :
    ∃ B, Selection X M B ∧ Within X B ∧ B.Nodup :=
  IbisLevel.repair (block h p) v (by omega)

theorem one (h : Incl X (shade L)) (p : L.Perm (Q++A.map pair))
    (v : 2≤A.length) : Reserve X L 1 := by
  have a := IbisTotal.positive A v
  apply IbisLevel.gain h p (IbisTotal.universal _ _)
  omega

end Ternary.IbisGain
