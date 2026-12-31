import Ternary.TagRemovalSum

/-! Reduce a small list to a smaller dimension at any nonfull column. -/
namespace Ternary.TagRemoval
open Cycle Lift
set_option maxHeartbeats 7630000
set_option maxRecDepth 7636

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)

/-- A small double cover has a small slice at every deficient tag column. -/
theorem descent {L : List (Box (d+1))} (h : Double L) (n : L.length≤2^(d+1))
    {i : Fin (d+1)} (m : ¬Full L i) :
    ∃ x : Hue, Double (restrictList L i x) ∧ (restrictList L i x).length≤2^d := by
  obtain ⟨a,p⟩ := absent m
  have t := exact_sum p
  rw [Nat.pow_succ] at n
  by_cases s : (restrictList L i (alt a false)).length≤2^d
  · exact ⟨_,restrict_double h _ _,s⟩
  exact ⟨alt a true,restrict_double h _ _,by omega⟩

theorem minimal_full {L : List (Box (d+1))} (h : Double L) (n : L.length≤2^(d+1))
    (s : ∀ M : List (Box d), Double M → 2^d<M.length) (i : Fin (d+1)) : Full L i := by
  apply Classical.byContradiction
  intro m
  obtain ⟨x,p,q⟩ := descent h n m
  exact Nat.not_lt_of_ge q (s _ p)

end Ternary.TagRemoval
