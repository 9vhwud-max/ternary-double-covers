import Ternary.SorrelCornerMasks

/-! Subset polynomial evaluation without a coefficient library. -/
namespace Ternary.SorrelCorner
open Cycle Lift
set_option maxHeartbeats 14270000
set_option maxRecDepth 14276

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelLift (twist side localQ)
open SorrelRim (whole)
open SorrelShape (mass)
open SorrelTravel (tri Pay)
open SorrelThin (flux)
def evalQ (n : Nat) (G : Bitset → Rat) (s : Rat) :=
  tot (sets n) (fun v => s^deg v * G v)

theorem many (n : Nat) :
    (sets n).length=2^n := SorrelProduct.cardinal choices n

theorem ep (n : Nat) (s : Rat) (G : Bitset → Rat) :
    evalQ (n+1) G s=
      evalQ n (fun v => G (false::v)) s+s*evalQ n (fun v => G (true::v)) s := by
  unfold evalQ sets
  rw [SorrelProduct.totalS]
  simp only [choices,SorrelSum.cons,SorrelSum.empty,Rat.add_zero,deg]
  rw [←SorrelSum.scale]
  congr 1
  apply SorrelSum.same
  intro v _
  rw [Rat.pow_succ]
  grind

theorem zero (n : Nat) (G : Bitset → Rat) :
    evalQ n G 0=G (emptySet n) := by
  induction n generalizing G with
  | zero =>
    unfold evalQ sets
    rw [SorrelProduct.total0]
    simp [deg,emptySet,Rat.one_mul]
  | succ n ih =>
    rw [ep,Rat.zero_mul,Rat.add_zero,ih]
    simp only [emptySet,List.replicate_succ]

theorem minus (n : Nat) (G H : Bitset → Rat) (s : Rat) :
    evalQ n (fun v => G v-H v) s=evalQ n G s-evalQ n H s := by
  simp only [evalQ,show ∀ u a b : Rat, u*(a-b)=u*a-u*b by intros; grind,SorrelSum.minus]

end Ternary.SorrelCorner
