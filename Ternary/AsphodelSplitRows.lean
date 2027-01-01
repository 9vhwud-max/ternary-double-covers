import Ternary.AsphodelSplitGaps

/-! The residual owner reaches two sites of the exposed row. -/
namespace Ternary.AsphodelSplit
open Cycle Lift
set_option maxHeartbeats 15460000
set_option maxRecDepth 15466

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
theorem edge_sites (h : Double L) (p : Fan L v z i j k a)
    (m : b∈units L z) (s : Seats L v b f) (y0 : axis z j=some y)
    (w0 : countAt L (child z j u)=0) :
    f∈units L (Moorhen.square v i j a y) ∧
    f∈units L (Moorhen.square v i j a u) := by
  have mf := (in_seats s).mpr (Or.inr rfl)
  have fi := host p.left.ai mf
  have fj := host p.right.ai mf
  have e := other_gap h p.left m s p.empty
  exact ⟨across mf fi fj e (skip mf fj (p.right.transverse.symm.trans y0)),
    across mf fi fj e (other_gap h p.right m s w0)⟩

end Ternary.AsphodelSplit
