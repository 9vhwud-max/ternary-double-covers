import Ternary.CurrawongPrices

/-! Price a star followed by each letter using one common physical order. -/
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

theorem first_count (h : Regular U) :
    hits U (lower bit none)≤number U 0 (sndIndex d) := by
  refine Nat.le_trans (pulse_count h) ?_
  apply total_le
  intro C _
  change ray C 0 (sndIndex d)≤flag C 0 (sndIndex d)
  unfold ray flag
  split
  next v => rw [ite_eq_left v.2];exact Nat.le_refl _
  exact Nat.zero_le _

noncomputable def switchedCost (U : List (List (Box (d+2)))) (v : Fin 3) :=
  sidePrice (sectionAt (orderGroups (flip d) U) v) 0

theorem both_ways (h : Regular U) (v : Fin 3) :
    Railbird.base U (lower (lower bit none) (some v))=switchedCost U v := by
  rw [←flip_price,letter_star (ordered h _)];rfl

theorem first_sum (h : Regular U) :
    costAt U 0 (sndIndex d)+switchedCost U 0+switchedCost U 1+switchedCost U 2≤
      2*sidePrice U 0+number U 0 (sndIndex d) := by
  have t := tariffs U (lower bit none) []
  simp only [crop,List.length_nil,Nat.add_zero,Greylag.four,star_total h,total_star h,
    both_ways h] at t
  have := first_count h;omega

end Ternary.Currawong
