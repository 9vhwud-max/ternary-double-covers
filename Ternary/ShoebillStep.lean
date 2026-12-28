import Ternary.ShoebillRate

/-! Removing the first star from an ordered test preserves the sample. -/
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

theorem zero_front (d k : Nat) : front d k (fun _ => 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [front];exact (Nat.zero_add _).trans ih

namespace Rate

theorem top_step {k : Nat} (b : Rate (d+k+1)) (i : Fin (d+k+1)) (R : Order (d+k)) :
    sample (k:=k+1) (d:=d) b (push i R)=(b.residual i).sample (d:=d) (k:=k) R := by
  simp only [sample,front,push_first,push_next]
  by_cases h : b.r i=0
  · have l : b.l i=0 := by have := b.bounded i;omega
    simp [residual,h,l]
  have q := b.small i
  have z : b.r i=1 := by omega
  have v : front d k (fun j => b.l (insert i (R.read j)))≤
      front d k (fun j => b.r (insert i (R.read j))) :=
    front_order (fun j => b.bounded _)
  simp [residual,zero_front,z]
  rw [deal_pair _ _ v]
  unfold deal
  repeat' first | split | omega

end Rate

end Ternary.Shoebill
