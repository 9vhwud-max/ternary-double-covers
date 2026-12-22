import Ternary.CometCore
import Ternary.Cycle

/-! A small counterexample to the universal support estimate in Appendix AV.
The full cube is *not* doubly covered. -/
namespace Ternary.DawnFind
open Lower CometCore
set_option maxHeartbeats 1500000

def ban (i j k : Fin 3) : Box 3 :=
  (Side.omitOne i, Side.omitOne j, Side.omitOne k, ())

def v := ban 2 0 0

def C := [ban 1 1 2, ban 1 2 0, ban 0 0 2, ban 0 2 1,ban 2 1 1]

theorem origin : (v::C).Perm (Cycle.wide 3) := by
  exact (List.perm_middle (a:=v) (l₁:=[ban 1 1 2,ban 1 2 0])
    (l₂:=[ban 0 0 2,ban 0 2 1,ban 2 1 1])).symm

theorem permTally {d : Nat} {A B : List (Box d)} (p : A.Perm B) (t : Point d) :
    tally A t = tally B t := by
  induction p with
  | nil => rfl
  | cons b h ih => simp only [tally,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
  | swap => simp only [tally,List.map_cons,List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem closed : Rooted (v::C) [] := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    rw [permTally origin]
    have := Cycle.certificate t
    omega
  · intro t
    rw [permTally origin]
    have := Cycle.certificate t
    change _ = 0
    omega

theorem rooted : Rooted C [v] := by
  have h (t : Point 3) : tally (v::C) t = hit v t + tally C t := by simp [tally]
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    have := closed.hits t
    rw [h] at this
    omega
  · intro t
    have a := closed.odd t
    rw [h] at a
    change _ = 0 at a
    have := hitBit v t
    rw [show tally [v] t = hit v t by simp [tally]]
    omega

theorem bills : bill C = 34 ∧ bill (v::C) = 42 := by decide +kernel

theorem excess : ¬Safe C ∧ ¬Safe (v::C) := by
  rw [Safe, Safe, bills.1, bills.2]; decide

theorem hole : tally (v::C) (2,2,2,()) = 0 ∧ ¬Double (v::C) := by
  have h : tally (v::C) (2,2,2,()) = 0 := by decide
  exact ⟨h,fun h' => by have := h' (2,2,2,());omega⟩

end Ternary.DawnFind
