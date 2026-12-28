import Ternary.ShearwaterReplace

/-! Replace two matched projections by one side or a doubled mask. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open OpalMerge
open scoped Classical
variable {d : Nat} {A : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem join_cost (h : Heavy A) (i : Fin (d+1))
    (B P : List (Box (d+1))) (a : Box d) (x y : Fin 3)
    (cap : B.length+P.length+2 ≤ A.length)
    (r : ∀ t, tally A t = tally B t + 2*tally P t +
      ((Side.one x).hit (axis t i) + (Side.one y).hit (axis t i))*hit a (shrink t i)) :
    False := by
  by_cases w : x=y
  · subst y
    let c := extendAt a i (Side.one x)
    refine smaller h B (c::P) (by simp;omega) ?_
    intro t
    change tally A t=tally B t+2*(hit c t+tally P t)
    unfold c
    rw [r,Nat.add_mul,joinBox]
    omega
  obtain ⟨z,u⟩ : ∃ z, ∀ v, (Side.one x).hit v+(Side.one y).hit v=(Side.omitOne z).hit v := by
    clear r
    revert x y;decide
  refine smaller h (extendAt a i (.omitOne z)::B) P (by simp;omega) ?_
  intro t
  change tally A t=hit (extendAt a i (.omitOne z)) t+tally B t+2*tally P t
  rw [r,u,joinBox]
  omega

end Ternary.Shearwater
