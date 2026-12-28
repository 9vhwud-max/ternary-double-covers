import Ternary.CurrawongUnique

/-! Validate the linear price on actual panels and add up their volumes. -/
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

variable {D : List (Box 6)} {H : List (List (Box 6))}

theorem credit_read {a : Box 6} (p : Panel D) (m : a∈D) :
    bonus D=credit (pairs a) := by
  have q := bonus_iff p m
  by_cases e : pairs a=6
  · rw [q.mpr e,credit,ite_eq_left e]
  have h : bonus D≠140 := fun y => e (q.mp y)
  rw [credit,ite_eq_right e]
  exact (dichotomy D).resolve_right h

theorem individual (p : Panel D) (t : Twice D) :
    22*Raven.arcs D+153*layer 1 D+4*Raven.volume D+9*layer 4 D≤
    bonus D+410*fee D+44*layer 2 D := by
  by_cases h : D=[]
  · subst D
    have e : Fulvetta.moving ([] : List (Box 6))=0 := by
      have k : variesAt ([] : List (Box 6))=(fun _ => 0) := by funext i;simp [variesAt,Changes]
      rw [Fulvetta.moving,k,sumI_zero]
    rw [Raven.short_zero (by decide : ([] : List (Box 6)).length<6)]
    have g : fee ([] : List (Box 6))=0 := rfl
    have w : Raven.volume ([] : List (Box 6))=0 := rfl
    simp only [layer,mixCount,e,g,w,Nat.zero_mul,Nat.add_zero]
    exact Nat.zero_le _
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ h
  have e := List.length_pos_of_mem m
  have y := pins p m
  have q := local_price (Fulvetta.profile p t e) (Fulvetta.upper p t e)
    (Fulvetta.rank_pairs p m) (by omega)
  have l : fee D=D.length-1 := by simp [fee,Greylag.live,Nat.ne_of_gt e]
  rw [Raven.panel_volume p m,credit_read p m]
  simp only [layer,l,show sumI (pin D)=6-pairs a by omega]
  exact q

theorem volume_all (H : List (List (Box d))) :
    total H Raven.volume=Raven.volume H.flatten := by
  induction H with
  | nil => rfl
  | cons D H ih =>
    rw [total_cons,ih,List.flatten_cons]
    simp [Raven.volume,total]

end Ternary.Currawong
