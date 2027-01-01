import Ternary.IbisGainMargin

/-! Two all-pair occurrences suffice for one arbitrary deletion. -/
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
theorem standard (h : Incl X (shade L)) (p : L.Perm (A.map pair++Q))
    (v : TraceStar.Loose Q) (t : A.length≠1) : Reserve X L 1 := by
  by_cases e : 2≤A.length
  · exact one h (p.trans List.perm_append_comm) e
  have z : A=[] := List.length_eq_zero_iff.mp (by omega)
  rw [z,List.map_nil,List.nil_append] at p
  exact IbisLevel.ordinary h fun b a => v b (p.mem_iff.mp a)

theorem removable (h : Incl X (shade L)) (p : L.Perm (A.map pair++Q))
    (v : TraceStar.Loose Q) (t : A.length≠1) (a : L.Perm (M++[g])) :
    ∃ B, Selection X M B := (IbisBalance.sharp.mp (standard h p v t)) M [g] a (Nat.le_refl _)

end Ternary.IbisGain
