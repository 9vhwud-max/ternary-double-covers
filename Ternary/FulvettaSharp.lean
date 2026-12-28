import Ternary.FulvettaProfile

/-! Computable profiles of two sharp configurations. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird FiberPair Tilia

def countMoves (C : List (Box d)) :=
  sumI (n:=d) (fun i =>
    if C.any (fun b => C.any fun c => decide (axis b i≠axis c i)) then 1 else 0)

theorem count_correct (C : List (Box d)) : countMoves C=moving C := by
  unfold countMoves moving
  congr 1
  funext i
  simp only [List.any_eq_true,decide_eq_true_eq,variesAt,Changes]
  split
  next e => exact (ite_eq_left e).symm
  next e => exact (ite_eq_right e).symm

def affine : List (Box 4) :=
  [(.omitOne 0,.omitOne 0,.omitOne 0,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 1,.omitOne 2,()),
   (.omitOne 0,.omitOne 2,.omitOne 2,.omitOne 1,()),
   (.omitOne 1,.omitOne 0,.omitOne 1,.omitOne 1,()),
   (.omitOne 1,.omitOne 1,.omitOne 2,.omitOne 0,()),
   (.omitOne 1,.omitOne 2,.omitOne 0,.omitOne 2,()),
   (.omitOne 2,.omitOne 0,.omitOne 2,.omitOne 2,()),
   (.omitOne 2,.omitOne 1,.omitOne 0,.omitOne 1,()),
   (.omitOne 2,.omitOne 2,.omitOne 1,.omitOne 0,())]

def test (A : List (Box d)) := (A.length,countMoves A,Raven.score A)

theorem samples :
    test Raven.twist=(6,3,6) ∧ test affine=(9,4,12) := by
  decide +kernel

theorem affine_ok : Panel affine ∧ Twice affine ∧ moving affine=4 ∧ Raven.arcs affine=12 := by
  have g := samples.2
  simp only [test,Prod.mk.injEq,count_correct,Raven.score_arcs] at g
  exact ⟨Drongo.certify (by decide +kernel),Drongo.verified (by decide +kernel),g.2⟩

end Ternary.Fulvetta
