import Ternary.DrongoJoint

/-! The original groups, and their unfiltered tails, are panels. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

def alignedAt (A : List (Box d)) (i : Fin d) : Bool :=
  (A.all (fun b => decide (zed (axis b i)=0))) ||
  [0,1,2].any (fun v => A.all (fun b => decide (axis b i=.one v)))

def shaped (A : List (Box d)) := (List.finRange d).all (alignedAt A)

theorem certify (e : shaped A=true) : Panel A := by
  intro i
  have g := List.all_eq_true.mp e i (by simp)
  rw [alignedAt,Bool.or_eq_true] at g
  rcases g with g|g
  · left;intro b m
    exact of_decide_eq_true (List.all_eq_true.mp g b m)
  obtain ⟨v,_,t⟩ := List.any_eq_true.mp g
  exact .inr ⟨v,fun b m => of_decide_eq_true (List.all_eq_true.mp t b m)⟩

def tails (C : List (Box 6)) : List (Box 3) := Row (Row (Row C))

theorem panels : ∀ C∈families, Panel C := by
  have g : families.all shaped=true := by decide +kernel
  exact fun C m => certify (List.all_eq_true.mp g C m)

theorem valid : ∀ C∈families, Panel (tails C) := by
  intro C m
  have q : Panel (Row C) := panel_sub (panels C m) (fun _ v => v)
  have t : Panel (Row (Row C)) := panel_sub q (fun _ v => v)
  exact panel_sub t (fun _ v => v)

end Ternary.Drongo
