import Ternary.TagReductionBalanced

/-! A small covered list on six slots needs both types of full column. -/
namespace Ternary.TagReduction
open Cycle Lift
set_option maxHeartbeats 7970000
set_option maxRecDepth 7976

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
open TagSix (Inside Rare)
theorem mixture {W : Atlas d} {L : List (Box d)} (p : Inside L W)
    (h : Double L) {s : Selection d} (t : free L s) (n : L.length<2^d+2^number s) :
    ∃ i j, i≠j ∧ Full L i ∧ Full L j ∧ Twice (fun u => W u i) ∧ ∃ a, Rare W j a := by
  obtain ⟨i,f,b⟩ := needs_balanced p h t n
  obtain ⟨j,g,a,r⟩ := TagSix.rare p h t n
  have e : i≠j := by intro w; subst j; exact incompatible b r
  exact ⟨i,j,e,f,g,b,a,r⟩

theorem necessary {W : Atlas d} {L : List (Box d)} (p : Inside L W)
    (h : Double L) (n : L.length≤2^d) :
    ∃ i j, i≠j ∧ Full L i ∧ Full L j ∧ Twice (fun u => W u i) ∧
      ∃ v, ∀ u, W u j=W v j → u=v := by
  let s : Selection d := fun _ => false
  have t : free L s := by intro i e; cases e
  obtain ⟨i,j,e,f,g,b,a,r⟩ := mixture p h t (by have := Nat.two_pow_pos (number s); omega)
  obtain ⟨c,m,y⟩ := g a
  obtain ⟨v,z⟩ := p c m
  have k := (z j g).symm.trans y
  exact ⟨i,j,e,f,g,b,v,fun u y => r u v (y.trans k) k⟩

end Ternary.TagReduction
