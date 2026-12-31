import Ternary.SuncrestSurvivors

/-! A full column after restriction came from a full column. -/
namespace Ternary.Suncrest
open Cycle Lift
set_option maxHeartbeats 7620000
set_option maxRecDepth 7626

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}

theorem source {L : List (Box (d+1))} {i : Fin (d+1)} {x : Hue} {b : Box d}
    (v : b∈restrictList L i x) :
    ∃ c∈L, shrink c i=b := by
  obtain ⟨c,m,e⟩ := List.mem_map.mp v
  exact ⟨c,(List.mem_filter.mp m).1,e⟩

def Full (L : List (Box d)) (i : Fin d) :=
  ∀ a : Hue, ∃ b∈L, word b i=a

theorem lift {L : List (Box (d+1))} {i : Fin (d+1)} {x : Hue} {j : Fin d}
    (f : Full (restrictList L i x) j) : Full L (old i j) := by
  intro a
  obtain ⟨b,t,h⟩ := f a
  obtain ⟨c,u,rfl⟩ := source t
  exact ⟨c,u,(label c i j).symm.trans h⟩

theorem absent {L : List (Box d)} {i : Fin d} (m : ¬Full L i) :
    ∃ a, ∀ b∈L, word b i≠a := by
  apply Classical.byContradiction
  intro t
  apply m
  intro a
  exact Classical.byContradiction fun e => t ⟨a,fun b h r => e ⟨b,h,r⟩⟩

end Ternary.Suncrest
