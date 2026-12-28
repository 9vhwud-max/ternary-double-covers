import Ternary.NunbirdReduce

/-! High signals cannot subsidize a saving deficit with disjoint low supports. -/
namespace Ternary.Nunbird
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
variable {s : Pattern d}

variable {W : List (List (Box 3))}

theorem seven_needed (h : Legal V) (g : ∀ C∈W, Panel C)
    (t : ∀ w, 1≤highs V w+lows W w) :
    7≤Railbird.base V bit+W.length := by
  apply Nat.le_of_not_gt;intro k
  obtain ⟨_,B,n,p,q⟩ := reduction h g t (by omega)
  have u : 7≤(W++Nene.atoms B).length := Fruitcrow.minimum p
  simp only [Nene.atoms,List.length_append,List.length_map] at u
  omega

theorem disjoint_eight (h : Legal V) (g : ∀ C∈W, Panel C)
    (t : ∀ w, 1≤highs V w+lows W w)
    (e : ∀ a b c, total W (fun C => surface C a b c)≤1) :
    8≤Railbird.base V bit+W.length := by
  apply Nat.le_of_not_gt;intro k
  obtain ⟨_,B,n,p,q⟩ := reduction h g t (by omega)
  have := Nene.eight p e
  omega

end Ternary.Nunbird
