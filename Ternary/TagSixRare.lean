import Ternary.TagSixProjected

/-! A six-slot counterexample must expose a unique label on some full column. -/
namespace Ternary.TagSix
open Cycle Lift
set_option maxHeartbeats 7670000
set_option maxRecDepth 7676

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
open Bronzejay (Atlas Six Twice pair_only)
open TagCrowd (number)

/-- An exceptional letter appears in at most one slot, possibly none. -/
def Rare (W : Atlas d) (i : Fin d) (a : Hue) :=
  ∀ u v : Six, W u i=a → W v i=a → u=v

theorem rare {L : List (Box d)} {W : Atlas d} (p : Inside L W)
    (h : Double L) {s : Selection d} (t : free L s) (n : L.length<2^d+2^number s) :
    ∃ i, Full L i ∧ ∃ a, Rare W i a := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_le_of_gt n
  apply surplus p _ h t
  intro i f a
  apply Classical.byContradiction
  intro m
  refine z ⟨i,f,a,?_⟩
  intro u v x y
  exact Classical.byContradiction fun k => m ⟨u,v,k,x,y⟩

theorem unique {L : List (Box d)} {W : Atlas d} (p : Inside L W)
    (h : Double L) (n : L.length≤2^d) :
    ∃ i, Full L i ∧ ∃ a, ∃ r, W r i=a ∧ ∀ t, W t i=a → t=r := by
  let s : Selection d := fun _ => false
  have f : free L s := by intro _ e;cases e
  obtain ⟨i,u,a,v⟩ := rare p h f (by have := Nat.two_pow_pos (number s);omega)
  obtain ⟨c,k,m⟩ := u a
  obtain ⟨r,w⟩ := p c k
  have b := (w i u).symm.trans m
  exact ⟨i,u,a,r,b,fun t e => v t r e b⟩

end Ternary.TagSix
