import Ternary.CurrawongPanel

/-! Closing the gap: the integral certificate gives a margin of twenty-two. -/
namespace Ternary.Currawong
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
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

variable {H : List (List (Box 6))}

theorem aggregate (h : Regular H) :
    22*total H Raven.arcs+153*total H (layer 1)+4*1458+9*total H (layer 4)≤
    140+410*wallet H+44*total H (layer 2) := by
  have k := total_le H _ _ (fun D m => individual (h.panel _ m) (twice h m))
  simp only [total_plus,total_scale,volume_all] at k
  have f := Raven.whole h.physical
  have v : Raven.volume H.flatten=1458 := by
    rw [show Raven.volume ([] : List (Box 6))=0 from rfl] at f
    exact f
  rw [v] at k
  have := total_bonus h
  unfold wallet
  omega

theorem joint (h : Regular H) :
    69052+9*total H (layer 4)≤1070*wallet H+12*total H (layer 1) := by
  have := aggregate h
  have := numeric h
  omega

theorem first_cap (h : Regular H) :
    total H (layer 1)+576≤12*wallet H := by
  have g (i : Fin 6) : sidePrice H i+96≤2*wallet H :=
    lower_step h (w:=32) (fun _ t => through (by decide) t) i
  have y := sumI_mono g
  rw [sumI_add,first_layer,constant_sum,constant_sum] at y
  omega

theorem cut_bound (h : Regular H) :
    76504≤1214*wallet H := by
  have := first_cap h
  have := joint h
  have := four_stars h
  omega

theorem six (h : Regular H) : 64≤wallet H := by
  have := cut_bound h
  omega

end Ternary.Currawong
