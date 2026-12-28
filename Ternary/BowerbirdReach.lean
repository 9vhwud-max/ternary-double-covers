import Ternary.BowerbirdRays

/-! Combine effective fan pressure with the tag surcharge for every pair. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

theorem pulse_count {U : List (List (Box (d+2)))} (h : Regular U) :
    hits U (lower bit none)≤reach U 0 (0 : Fin (d+1)).succ :=
  total_le _ _ _ (fun C m => effective (h.panel C m) (twice h m))

theorem both_prices {U : List (List (Box 5))} (h : Regular U) :
    31≤2*sidePrice U 0+reach U 0 1 ∧
    (wallet U≤33 → 32≤2*sidePrice U 0+reach U 0 1) := by
  obtain ⟨s,v⟩ := actual h.physical h.solid h.panel
  have g := clean_four (branch_good (start_good s) none)
    (branch_cover v none) (star_clean s)
  have t : hits U (lower bit none)≤reach U 0 1 := pulse_count h
  have z : (crop none ([] : List (Box 5))).length=0 := rfl
  rw [star_total h,z] at g
  refine ⟨by omega,?_⟩
  intro k
  have a := spent U
  have p := Babbler.pressure32 h.physical h.solid h.panel (by rw [List.length_nil];omega)
  rw [star_total h,z] at p
  omega

theorem all_prices {U : List (List (Box 5))} (h : Regular U) (i j : Fin 5) (e : i≠j) :
    31≤2*sidePrice U i+reach U i j ∧
    (wallet U≤33 → 32≤2*sidePrice U i+reach U i j) := by
  obtain ⟨R,x,y⟩ := double_order (show (0 : Fin 5)≠1 by decide) e
  have q := both_prices (ordered h R)
  rwa [shift_total,moved_reach,x,y,same_wallet] at q

end Ternary.Bowerbird
