import Ternary.MaskEdgeGlobal

/-! The charged occurrence has exactly one matching singleton. -/
namespace Ternary.MaskCriterion
open Cycle Lift
set_option maxHeartbeats 9100000
set_option maxRecDepth 9106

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
theorem separate {e : Colors d} {y : Bits d} {i : Fin d} {c : Box d}
    (v : 0<only e y i c) :
    ¬Low e c ∧ ∀ j, coord c j=Side.one (e j) → j=i := by
  have g := MaskFlow.single v
  constructor
  · rintro ⟨z,u⟩
    have p := (test _ _).mp u i
    simp [g,sample,Side.hit,away] at p
  intro j m
  by_cases a : j=i
  · exact a
  have t : contact c (edge e y i)=1 := by
    unfold only at v
    split at v
    · exact (MaskShare.bit _ _).resolve_left (Nat.ne_of_gt v)
    omega
  have p := (test _ _).mp t j
  simp [m,edge,Larkjay.other _ _ a,sample,Side.hit,away] at p

def Single (e : Colors d) (c : Box d) (i : Fin d) :=
  coord c i=Side.one (e i) ∧ ∀ j, coord c j=Side.one (e j) → j=i

theorem locate {L : List (Box d)} {e : Colors d} {y : Bits d} {i : Fin d} {c : Box d}
    (v : 0<fee L e y i c) : ¬Low e c ∧ Single e c i := by
  have u : 0<only e y i c := Nat.pos_of_ne_zero fun h => by simp [fee,h] at v
  exact ⟨(separate u).1,MaskFlow.single u,(separate u).2⟩

end Ternary.MaskCriterion
