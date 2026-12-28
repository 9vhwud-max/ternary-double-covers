import Ternary.CurrawongMirror

/-! Evaluate two-star prices directly from the two selected columns. -/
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

noncomputable def twoStar (C : List (Box d)) (i j : Fin d) :=
  fee C*(pin C i*pin C j)+variesAt C i*pin C j+pin C i*variesAt C j

noncomputable def costAt (V : List (List (Box d))) (i j : Fin d) :=
  total V (fun D => twoStar D i j)

theorem pair_price (p : Panel A) (i j : Fin d) :
    deal (fee A) (wide A i+wide A j) (variesAt A i+variesAt A j)=twoStar A i j := by
  have u := bounds p i;have v := bounds p j
  rcases show pin A i=0 ∨ pin A i=1 by omega with a|a <;>
    rcases show pin A j=0 ∨ pin A j=1 by omega with b|b <;>
    simp only [twoStar,a,b,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one,deal] <;>
    (repeat' first | split | omega)

theorem twice_star (p : Panel C) (t : Twice C) :
    save (cut (cut (bit C) none) none)=twoStar C 0 (sndIndex d) := by
  have a := star_table (d:=d) (k:=2) p t
  simp only [Shoebill.rest,front,Nat.add_zero] at a
  exact a.trans (pair_price p _ _)

theorem total_star (h : Regular U) :
    Railbird.base U (lower (lower bit none) none)=costAt U 0 (sndIndex d) :=
  congrArg List.sum (List.map_congr_left fun _ m => twice_star (h.panel _ m) (twice h m))

theorem cost_move (R : Order d) (V : List (List (Box d))) (i j) :
    costAt (orderGroups R V) i j=costAt V (R.read i) (R.read j) := by
  simp [costAt,total,orderGroups,Function.comp_def,twoStar,fee,Greylag.live,pin,variesAt,
    shift_changes,shift_pin]

end Ternary.Currawong
