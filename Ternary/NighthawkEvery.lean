import Ternary.NighthawkPositions

/-! A five-dimensional shortfall needs three groups at each ordered pair. -/
namespace Ternary.Nighthawk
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
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

theorem all_pairs {V : List (List (Box 5))} {M : List (Box 5)}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C)
    (v : V.flatten.length+M.length<32+groups V) (i j : Fin 5) (u : i≠j) :
    3≤number V i j := by
  let R := firstTwo i j
  have y := three_forced (ordered_mixed R h) (ordered_solid R h e) (ordered_panels R p)
  obtain ⟨a,b⟩ := ordered_cost R V
  obtain ⟨s,t⟩ := positions i j u
  rw [a,b,List.length_map,ordered_number] at y
  change R.read 0=i at s
  change R.read 1=j at t
  rw [s,t] at y
  exact y v

end Ternary.Nighthawk
