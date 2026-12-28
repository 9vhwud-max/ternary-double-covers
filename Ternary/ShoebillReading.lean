import Ternary.ShoebillAverage

/-! Read a multi-star sample in the original sides, before any reordering. -/
namespace Ternary.Shoebill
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
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

noncomputable def card (C : List (Box d)) : Rate d where
  m := fee C
  r := wide C
  l := fun i => min (variesAt C i) (wide C i)
  bounded := fun _ => Nat.min_le_right _ _
  small := fun i => by unfold wide;omega

theorem card_moves (p : Panel A) : (card A).l=variesAt A :=
  funext (fun i => Nat.min_eq_left (bounds p i).1)

theorem card_measure (p : Panel A) (k : Nat) :
    (card A).measure k=mixCount k (fee A) (sumI (pin A)) (Fulvetta.moving A) := by
  have v : (fun i => 1-(card A).r i)=pin A := by
    funext i
    change 1-wide A i=pin A i
    have := (bounds p i).2.2
    omega
  rw [Rate.measure,Rate.singles,v,Rate.changes,card_moves p];rfl

theorem read_sample {k : Nat} {C : List (Box (d+k))} (p : Panel C) (t : Twice C)
    (R : Order (d+k)) :
    (card C).sample (k:=k) (d:=d) R=save (rest d k (bit (C.map (reorder R.read)))) := by
  rw [star_table (order_panel R p) (order_twice R t),Rate.sample,card_moves p]
  change deal (fee C) (front d k (fun i => wide C (R.read i))) _=_
  have z : wide (C.map (reorder R.read))=fun i => wide C (R.read i) := by
    funext i;simp only [wide,pin,shift_pin]
  have y : variesAt (C.map (reorder R.read))=fun i => variesAt C (R.read i) := by
    funext i;simp only [variesAt,shift_changes]
  simp only [z,y,fee,Greylag.live,List.length_map]

end Ternary.Shoebill
