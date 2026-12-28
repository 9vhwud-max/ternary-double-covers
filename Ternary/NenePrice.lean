import Ternary.NenePaid

/-! Sharp distinction between the first pair star and two stars. -/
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

theorem first_price {G : List (List (Box 4))} {B : List (Box 4)}
    (h : Mixed G.flatten B) (e : Solid G) (p : ∀ C∈G, Panel C)
    (q : ∀ C∈G, DoubleSide C) :
    8≤Railbird.base G (lower bit none)+(crop none B).length := by
  have r := reduced (branch h e p q)
  have f (a b c) : total (paid (G.map Row)) (fun P => surface P a b c)≤1 := by
    exact Nat.le_trans (Nat.le_of_eq (same_signals (G.map Row) (here (d:=3) (a,b,c,()))))
      (unshared h e q (a,b,c,()))
  have t := eight r f
  have u := paid_cost (G.map Row)
  have v : Railbird.base (G.map Row) firstBit=Railbird.base G (lower bit none) := by
    unfold Railbird.base total;rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro C m
    change save (firstBit (Row C))=save (cut (sheet C high) none)
    rw [free (q C m),high_shift];rfl
  rw [v] at u;omega

end Ternary.Nene
