import Ternary.NeneCost

/-! The actual panels and their suffixes. -/
namespace Ternary.Nene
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
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
def tails (C : List (Box 5)) : List (Box 3) := Row (Row C)

theorem panels : ∀ C∈families, Panel C := by
  have g : families.all Drongo.shaped=true := by decide +kernel
  exact fun C m => Drongo.certify (List.all_eq_true.mp g C m)

theorem valid : ∀ C∈families, Panel (tails C) := by
  intro C m
  have q : Panel (Row C) := panel_sub (panels C m) (fun _ v => v)
  exact panel_sub q (fun _ v => v)

end Ternary.Nene
