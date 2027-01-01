import Ternary.CitrineRangeBounds

/-! Increase the height by a multiple of the signal. -/
namespace Ternary.CitrineTall
open Cycle Lift
set_option maxHeartbeats 12540000
set_option maxRecDepth 12546

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidDeep (Meter goes Rise Sync)
open BraidPlan (Via)
open BraidSupply (connect)
open MyrrhBloom (Gate)
variable {k F G A B m n i j t d a b u v w g : Nat} {X Y : Family}
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
variable {d' a' b' : Nat} {l l' r r' : Y.board.Key}
open CitrineRange (Limit Rule Read limit stationary changes)
def pad (k : Nat) (S : Meter X) : Meter X where
  f := S.f
  a := fun x => S.a x+k*S.f x
  b := S.b
  c := S.c

theorem raise (p : Rise S x y d a b) (k : Nat) : Rise (pad k S) x y d (a+k*d) b :=
  ⟨p.move,p.first,BraidSupply.pair p.height p.first k,p.index⟩

theorem enlarge (p : Limit F A 1 d a b (x=y)) (k : Nat) :
    Limit F (A+k*F) (k+1) d (a+k*d) b (x=y) := by
  refine ⟨p.signal,Nat.add_lt_add_of_lt_of_le p.height
    (Nat.mul_le_mul_left k (Nat.le_of_lt p.signal)),p.zero,?_⟩
  rcases p.gap with ⟨rfl,rfl,rfl⟩|⟨t,q⟩
  · exact Or.inl ⟨rfl,by simp,rfl⟩
  have h : k*1≤k*d := Nat.mul_le_mul_left k t
  rw [Nat.mul_one] at h
  exact Or.inr ⟨t,by omega⟩

end Ternary.CitrineTall
