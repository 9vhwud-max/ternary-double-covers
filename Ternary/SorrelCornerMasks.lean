import Ternary.SorrelFrameTests

/-! Enumerating all Boolean subsets including the empty one. -/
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
abbrev Bitset := List Bool

def choices : List Bool := [false,true]

def sets (n : Nat) := words choices n

def deg : Bitset → Nat
  | [] => 0
  | false::v => deg v
  | true::v => deg v+1

def emptySet (n : Nat) : Bitset := List.replicate n false

theorem has (n : Nat) : emptySet n∈sets n := by
  unfold sets emptySet
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [List.replicate_succ,words,List.mem_flatMap]
    exact ⟨false,by decide,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem degree (n : Nat) : deg (emptySet n)=0 := by
  unfold emptySet
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,deg,ih]

end Ternary.SorrelCorner
