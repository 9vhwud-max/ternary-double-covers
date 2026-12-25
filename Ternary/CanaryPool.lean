import Ternary.CanarySmall

/-! Split the second fan using consecutive sublists. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
def frag (x y : Seat) (a n : Nat) :=
  (((pool x).drop a).take n).all (unpack keep x y)

theorem fuse {a b c : Nat}
    (u : frag x y a b=true) (v : frag x y (a+b) c=true) :
    frag x y a (b+c)=true := by
  unfold frag at *
  rw [List.take_add,List.all_append,List.drop_drop,u,v,Bool.and_self]

theorem single {a n : Nat}
    (u : frag x y a n=true)
    (e : ((pool x).drop a).head?=some y)
    (m : ((pool x).drop a).length≤n) :
    group keep x a 1=true := by
  unfold frag at u; unfold group
  rw [List.take_of_length_le m] at u
  cases h : (pool x).drop a with
  | nil => rfl
  | cons w ws =>
    rw [h,List.head?_cons,Option.some.injEq] at e
    subst w
    rw [h] at u
    rw [scan,rowOK,u,scan]
    rfl

end Ternary.Canary
