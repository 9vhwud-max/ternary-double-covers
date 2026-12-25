import Ternary.CanaryRelabel

/-! Concatenate adjacent certificates at explicit endpoints. -/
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
/-- Expose each sum as a numeral before returning to the Boolean check.
This avoids normalizing a large predicate during conversion. -/
theorem combine (x : Seat) (a b c : Nat)
    (u : group keep x 0 a=true) (v : group keep x a b=true) (e : a+b=c) :
    group keep x 0 c=true := by
  subst c
  apply link (a:=0) (b:=a) (c:=b) u
  rw [Nat.zero_add]
  exact v

theorem merge (x y : Seat) (a b i c d : Nat)
    (u : frag x y a b=true) (v : frag x y i c=true)
    (e : a+b=i) (t : b+c=d) : frag x y a d=true := by
  subst i d
  exact fuse u v

def landing (x y : Seat) (a : Nat) :=
  match ((pool x).drop a).head? with
  | none => false
  | some w => alike y w

theorem slot {a n : Nat} (u : frag x y a n=true)
    (e : landing x y a=true) (m : ((pool x).drop a).length≤n) :
    group keep x a 1=true := by
  refine single u ?_ m
  unfold landing at e
  cases t : ((pool x).drop a).head? with
  | none => rw [t] at e; contradiction
  | some w =>
    rw [t] at e
    exact congrArg some (alike_iff.mp e).symm

end Ternary.Canary
