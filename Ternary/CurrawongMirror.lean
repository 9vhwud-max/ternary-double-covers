import Ternary.CurrawongExchange

/-! A letter and a star commute on distinct original coordinates. -/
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

theorem flip_vol (b : Box (d+2)) (w : Window (d+2)) :
    vol w (reorder (flip d).read b)=vol (turn w) b := by
  rw [switched]
  change overlap w.1 b.2.1*(overlap w.2.1 b.1*vol w.2.2 b.2.2)=
    overlap w.2.1 b.1*(overlap w.1 b.2.1*vol w.2.2 b.2.2)
  ac_rfl

theorem flip_bit (C : List (Box (d+2))) (w : Window (d+2)) :
    bit (C.map (reorder (flip d).read)) w=bit C (turn w) := by
  simp [bit,total,Function.comp_def,flip_vol]

theorem flip_price (U : List (List (Box (d+2)))) (x y : Cut) :
    Railbird.base (orderGroups (flip d) U) (lower (lower bit x) y)=
      Railbird.base U (lower (lower bit y) x) := by
  have u (D : List (Box (d+2))) :
      lower (lower bit x) y (D.map (reorder (flip d).read))=lower (lower bit y) x D :=
    funext (fun w => flip_bit D (x,y,w))
  simp [orderGroups,Railbird.base,total,Function.comp_def,u]

theorem letter_star (h : Regular U) (v : Fin 3) :
    Railbird.base U (lower (lower bit (some v)) none)=sidePrice (sectionAt U v) 0 := by
  rw [←star_total (letter h v)]
  have u (D : List (Box (d+2))) :
      lower bit (some v) D=bit (crop (some v) D) := fixed _ high v
  unfold Railbird.base total sectionAt
  rw [List.map_map]
  apply congrArg List.sum;apply List.map_congr_left
  intro D _
  change save (cut (lower bit (some v) D) none)=save (cut (bit (crop (some v) D)) none)
  rw [u]

end Ternary.Currawong
