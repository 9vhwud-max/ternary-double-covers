import Ternary.MaskEchoFocus

/-! Recover the outside bits from a third-point occurrence. -/
namespace Ternary.MaskEcho
open Cycle Lift
set_option maxHeartbeats 9120000
set_option maxRecDepth 9126

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
open MaskEdge (Low credit quiet lowCount blank cost)
open MaskCriterion (Single)
theorem paid {e : Colors d} {y : Bits d} {i : Fin d} {c : Box d}
    (a : 0<only e y i c) : only e y i c=1 ∧ contact c (edge e y i)=1 := by
  unfold only at *
  split at a
  · rename_i u
    have p : contact c (edge e y i)=1 := (MaskShare.bit _ _).resolve_left (Nat.ne_of_gt a)
    exact ⟨(ite_eq_left u).trans p,p⟩
  omega

theorem exterior {e : Colors d} {y z : Bits d} {i j : Fin d} {c : Box d}
    (a : 0<only e y i c) (p : 0<only e z i c) (t : mask e c j=false) : y j=z j := by
  have n : j≠i := by
    intro k
    subst j
    simp [mask,Reedjay.special,word,MaskFlow.single a,Amberwing.tag] at t
  have x := (test _ _).mp (paid a).2 j
  have v := (test _ _).mp (paid p).2 j
  simp only [edge,Larkjay.other _ _ n] at x v
  rcases MaskShare.distinct (e j) (y j) (z j) (coord c j) x v with u|u
  · exact u
  simp [mask,Reedjay.special,word,u,Amberwing.tag] at t

end Ternary.MaskEcho
