import Ternary.SorrelCollisionProducts

/-! A simultaneous choice at each axis. -/
namespace Ternary.SorrelCollision
open Cycle Lift
set_option maxHeartbeats 13880000
set_option maxRecDepth 13886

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
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
theorem meeting (s : V.length=I.length)
    (a : across f I V≠0) (b : across g I V≠0) (c : across k I V≠0)
    {i : α} (hi : i∈I) :
    ∃ t, f i t≠0 ∧ g i t≠0 ∧ k i t≠0 := by
  induction I generalizing V with
  | nil => cases hi
  | cons j I ih =>
    cases V with
    | nil => simp at s
    | cons t V =>
      rw [across] at a b c
      rcases List.mem_cons.mp hi with rfl|u
      · exact ⟨t,(nz a).1,(nz b).1,(nz c).1⟩
      exact ih (Nat.succ.inj s) (nz a).2 (nz b).2 (nz c).2 u

theorem size {U : List β} (s : V∈words U n) : V.length=n := by
  induction n generalizing V with
  | zero =>
    simp [words] at s
    simp [s]
  | succ n ih =>
    rw [words,List.mem_flatMap] at s
    obtain ⟨t,_,m⟩ := s
    obtain ⟨V,u,rfl⟩ := List.mem_map.mp m
    rw [List.length_cons,ih u]

end Ternary.SorrelCollision
