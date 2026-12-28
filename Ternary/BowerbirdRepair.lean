import Ternary.BowerbirdPressure

/-! Pay twice the one-star shortfall at the physical five-dimensional root. -/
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

variable {U : List (List (Box 5))} {i : Fin 5}

theorem near_minimum (h : Regular U) (n : wallet U≤33) (i : Fin 5) :
    16≤sidePrice U i := by
  apply Nat.le_of_not_gt;intro k
  have p : Dense U i (32-2*sidePrice U i) := by
    refine ⟨by omega,fun j s => ?_⟩
    have := (all_prices h i j (Ne.symm s)).2 n
    omega
  have := fan_load h p
  have := fan_bound h i
  omega

theorem deep_loss (h : Regular U) (i : Fin 5) (k : sidePrice U i≤14) :
    252≤wallet U+15*sidePrice U i := by
  have p : Dense U i (31-2*sidePrice U i) := by
    refine ⟨by omega,fun j s => ?_⟩
    have := (all_prices h i j (Ne.symm s)).1
    omega
  have := fan_load h p
  have := fan_bound h i
  omega

/-- A price drop on a star is at least doubly paid in the physical section. -/
theorem repair (h : Regular U) (i : Fin 5) :
    64≤wallet U+2*sidePrice U i := by
  have a := through (by decide) h
  by_cases e : wallet U≤33
  · have := near_minimum h e i;omega
  by_cases l : sidePrice U i≤14
  · have := deep_loss h i l;omega
  omega

theorem mixed_repair {U : List (List (Box 5))} {M : List (Box 5)}
    (h : Mixed U.flatten M) (g : Solid U) (p : ∀ C∈U, Panel C) (i : Fin 5) :
    64+groups U≤U.flatten.length+M.length+2*sidePrice (pack U M) i := by
  have := repair (packed h g p) i
  have := packed_price U M;omega

end Ternary.Bowerbird
