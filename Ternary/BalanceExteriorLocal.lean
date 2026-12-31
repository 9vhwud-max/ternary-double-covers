import Ternary.BalanceSumsNecessary

/-! Balance at two axes does not require global balance. -/
namespace Ternary.BalanceExterior
open Cycle Lift
set_option maxHeartbeats 8280000
set_option maxRecDepth 8286

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagObstruction (joint)
open BalanceWeight (mix freeze faces Outside)
def Local (W : Atlas d) (i j : Fin d) :=
  Twice (fun t => W t i) ∧ Twice (fun t => W t j)

def keep (i j : Fin d) : Bits d := fun a => decide (a≠i ∧ a≠j)

theorem balanced {W : Atlas d} {i j : Fin d} (h : Local W i j) :
    Balanced (freeze W (keep i j)) := by
  apply BalanceWeight.balanced
  intro k b
  have n := of_decide_eq_false b
  by_cases x : k=i
  · subst k;exact h.1
  have a : k=j := Classical.byContradiction fun y => n ⟨x,y⟩
  subst k;exact h.2

theorem first (W : Atlas d) (i j : Fin d) (s : Six) :
    freeze W (keep i j) s i=W s i := by simp [freeze,keep]

theorem second (W : Atlas d) (i j : Fin d) (s : Six) :
    freeze W (keep i j) s j=W s j := by simp [freeze,keep]

theorem occupied (W : Atlas d) (i j : Fin d) :
    occ (freeze W (keep i j)) i j=occ W i j := by
  funext a b
  simp only [occ,first,second]

theorem dichotomy {W : Atlas d} {i j : Fin d} (h : Local W i j) :
    Avoid (occ W i j) ∨ ∃ a b, Block (occ W i j) a b := by
  rw [←occupied W i j]
  exact TagPairs.dichotomy (balanced h) i j

end Ternary.BalanceExterior
