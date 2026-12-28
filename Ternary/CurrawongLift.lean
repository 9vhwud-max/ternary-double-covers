import Ternary.CurrawongTranspose

/-! A joint six-dimensional constraint using all thirty physical comparisons. -/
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

variable {a b w : Nat}

theorem combine (p : Law (d+1) a b w) (h : Regular U) :
    (d+1)*((d+2)*(3*w))+a*((d+1)*total U (layer 1))+b*(2*total U (layer 2))≤
    (d+1)*((d+2)*(2*(a*wallet U)))+2*(b*((d+1)*total U (layer 1)))+
      b*total U Raven.arcs := by
  have y := on_pairs _ _ (transfer p h)
  rwa [drop_add,drop_add,scalar_sum,drop_mul,drop_mul,right_sum,count h.panel,
    drop_add,drop_add,scalar_sum,drop_mul,drop_mul,drop_mul,left_sum,ordered_edges,first_layer] at y

theorem five_law : Law 5 1 2 64 := by
  intro H h j
  rw [Nat.one_mul]
  exact repair h j

theorem numeric {H : List (List (Box 6))} (h : Regular H) :
    5760+4*total H (layer 2)≤60*wallet H+15*total H (layer 1)+2*total H Raven.arcs := by
  have t := combine (d:=4) five_law h
  omega

theorem pressure {H : List (List (Box 6))} (h : Regular H) (z : wallet H<64) :
    1980+4*total H (layer 2)≤15*total H (layer 1)+2*total H Raven.arcs ∧
    total H (layer 1)≤180 ∧ 60≤total H (layer 4) := by
  exact ⟨by have := numeric h;omega,bound_sum (six_star h z),four_stars h⟩

end Ternary.Currawong
