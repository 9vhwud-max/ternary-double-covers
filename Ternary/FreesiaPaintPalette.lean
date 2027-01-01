import Ternary.FreesiaDrawMoment

/-! Vector labels on lists need no assumption of distinctness. -/
namespace Ternary.FreesiaPaint
open Cycle Lift
set_option maxHeartbeats 17180000
set_option maxRecDepth 17186

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
abbrev InkAt (α β : Type) := List α → α → β

def Coloured (C : List β) (f : InkAt α β) :=
  ∀ t b, f t b ∈ C

theorem paint (C : List β) (x : List α) (f : α → β)
    (v : ∀ a, f a ∈ C) :
    x.map f ∈ sample x.length C := by
  induction x with
  | nil => simp [sample_empty]
  | cons a x ih =>
    rw [List.map_cons,List.length_cons,sample,List.replicate_succ]
    exact prepend (v a) ih

theorem read_vec {x : List α} {f g : α → β} (e : x.map f=x.map g)
    {a : α} (ha : a ∈ x) : f a=g a := by
  induction x with
  | nil => contradiction
  | cons i x ih =>
    simp only [List.map_cons,List.cons.injEq] at e
    rcases List.mem_cons.mp ha with rfl|h
    · exact e.1
    exact ih e.2 h

end Ternary.FreesiaPaint
