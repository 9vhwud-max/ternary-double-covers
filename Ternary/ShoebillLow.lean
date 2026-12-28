import Ternary.ShoebillPrefix

/-! Any pair star kills a low signal, regardless of the other starred columns. -/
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

variable {k : Nat} {C : List (Box (d+k))}

theorem low_rest (p : Panel C) :
    save (rest d k (firstBit C))=
      if front d k (wide C)=0 then save (firstBit C) else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rest,front]
    by_cases q : DoubleSide C
    · have w : wide C 0=1 := by rw [wide,pin,ite_eq_left (show PairsAt C 0 from q)]
      rw [off q]
      change save (rest d k (fun _ => 0))=_
      rw [rest_off,blank,w,ite_eq_right (by omega)]
    obtain ⟨w,_,v,t⟩ := narrow p q
    rw [head_low t,ih (panel_sub p (fun _ m => m)),head_cost t,w,Nat.zero_add,
      show wide (Row C)=(fun j => wide C j.succ) from funext (tail_wide C)]
    rfl

def deal (m r l : Nat) := if r=0 then m else if r=1 then l else 0

theorem deal_pair {r l : Nat} (m z : Nat) (h : l≤r) :
    deal m (1+r) (z+l)=if r=0 then z else 0 := by
  unfold deal;repeat' first | split | omega

end Ternary.Shoebill
