import Ternary.PriceFixFormula

/-! Select rare values and fix all remaining bits at an endpoint. -/
namespace Ternary.PriceShape
open Cycle Lift
set_option maxHeartbeats 8570000
set_option maxRecDepth 8576

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
open BalanceWeight (mix faces Outside)
open BalanceMixed (Sparse)
open TagSix (Rare)
open BalanceExterior (Local)
theorem choose (W : Atlas d) :
    ∃ E e, Outside W E ∧ Sparse W E e := by
  classical
  let E := fun i => decide (¬Twice (fun s => W s i))
  have a (i : Fin d) : ∃ x, E i=true → Rare W i x := by
    by_cases u : E i=true
    · apply Classical.byContradiction
      intro k
      apply of_decide_eq_true u
      intro x
      apply Classical.byContradiction
      intro w
      refine k ⟨x,fun _ s t r y => ?_⟩
      exact Classical.byContradiction fun n => w ⟨s,t,n,r,y⟩
    exact ⟨0,fun h => (u h).elim⟩
  exact ⟨E,fun i => Classical.choose (a i),fun _ u =>
    Classical.byContradiction (of_decide_eq_false u),fun i => Classical.choose_spec (a i)⟩

def endAt (E : Bits d) (b : Bool) (x : Bits d) :=
  mix E x (fun _ => b)

def fixedAt (g : Tables d) (E : Bits d) (b : Bool) : Tables d :=
  fun s x => g s (endAt E b x)

theorem read_at (W : Atlas d) (g : Tables d) (E : Bits d) (b : Bool) (x : Colors d) :
    sum6 (fun s => fixedAt g E b s (observe (W s) x))=
      total (faces W g E x) (fun _ => b) := rfl

end Ternary.PriceShape
