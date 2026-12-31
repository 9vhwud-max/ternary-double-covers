import Ternary.BraidRollDisjoint

/-! A move either fixes the child key or enters through the first slot. -/
namespace Ternary.BraidRoll
open Cycle Lift
set_option maxHeartbeats 9630000
set_option maxRecDepth 9636

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
theorem stay (m : Move E x z) (y : Q.Key) (V : Entry Q) :
    Move (attach E y V) (x,y) (z,y) := by
  cases j : E.slots with
  | nil =>
    rw [BraidLine.quiet j]
    exact (BraidLine.stationary _ _ _ _ _ _).mpr ⟨m,rfl⟩
  | cons p U =>
    unfold Move
    rw [BraidLine.work j]
    change (z,y)∈rect (x::E.extra) [y]++rect p.zone V.extra
    exact List.mem_append.mpr (.inl (ForkCells.places m (by simp)))

theorem classify (v : Sound y V) (h : Move (attach E y V) (x,y) (z,w)) :
    (Move E x z ∧ w=y) ∨
      (∃ p, E.slots[0]?=some p ∧ z∈p.zone ∧ Move V y w ∧ w≠y) := by
  cases j : E.slots with
  | nil =>
    rw [BraidLine.quiet j] at h
    exact .inl ((BraidLine.stationary _ _ _ _ _ _).mp h)
  | cons p U =>
    unfold Move at h
    rw [BraidLine.work j] at h
    change (z,w)∈rect (x::E.extra) [y]++rect p.zone V.extra at h
    rcases List.mem_append.mp h with a|a
    · exact .inl ⟨(ForkCells.member.mp a).1,List.mem_singleton.mp (ForkCells.member.mp a).2⟩
    obtain ⟨b,c⟩ := ForkCells.member.mp a
    exact .inr ⟨p,rfl,b,List.mem_cons_of_mem _ c,fun eq =>
      (List.nodup_cons.mp v.distinct).1 (eq ▸ c)⟩

end Ternary.BraidRoll
