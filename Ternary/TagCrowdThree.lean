import Ternary.TagCrowdExcess

/-! A small list requires three distinct core words meeting at one full column. -/
namespace Ternary.TagCrowd
open Cycle Lift
set_option maxHeartbeats 7660000
set_option maxRecDepth 7666

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)
open TagCore (Matches CoreCap)
open TagLift (Selection free bonus Lifts promote)

theorem crowded {L : List (Box d)} (h : Double L)
    {s : Selection d} (f : free L s) (n : L.length<2^d+2^number s) :
    ∃ i, Full L i ∧ ∃ a, ∀ u v : Colors d,
      ∃ b∈L, word b i=a ∧ ¬Matches L (word b) u ∧ ¬Matches L (word b) v := by
  apply Classical.byContradiction
  intro t
  apply Nat.not_le_of_gt n
  apply surplus _ h f
  intro i p a
  apply Classical.byContradiction
  intro e
  apply t
  refine ⟨i,p,a,?_⟩
  intro u v
  apply Classical.byContradiction
  intro y
  refine e ⟨u,v,?_⟩
  intro b k z
  by_cases m : Matches L (word b) u
  · exact Or.inl m
  exact Or.inr (Classical.byContradiction fun q => y ⟨b,k,z,m,q⟩)

theorem three {L : List (Box d)} (h : Double L) (n : L.length≤2^d) :
    ∃ i, Full L i ∧ ∃ c∈L, ∃ e∈L, ∃ b∈L, word c i=word e i ∧ word c i=word b i ∧
      ¬Matches L (word e) (word c) ∧ ¬Matches L (word b) (word c) ∧ ¬Matches L (word b) (word e) := by
  let s : Selection d := fun _ => false
  have f : free L s := by intro _ p; cases p
  obtain ⟨i,p,a,t⟩ := crowded h f (by have := Nat.two_pow_pos (number s);omega)
  obtain ⟨c,u,w,_,_⟩ := t (fun _ => 0) (fun _ => 0)
  obtain ⟨e,v,x,g,_⟩ := t (word c) (word c)
  obtain ⟨b,m,y,j,k⟩ := t (word c) (word e)
  exact ⟨i,p,c,u,e,v,b,m,w.trans x.symm,w.trans y.symm,g,j,k⟩

end Ternary.TagCrowd
