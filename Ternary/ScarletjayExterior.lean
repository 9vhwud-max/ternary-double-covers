import Ternary.ScarletjayMissing

/-! Use one set of weights on a whole subfamily. -/
namespace Ternary.Scarletjay
open Cycle Lift
set_option maxHeartbeats 7460000
set_option maxRecDepth 7466

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}

def Omits (P : Nightsun.Family d) (i j : Fin d) :=
  ∀ l, l≠i → l≠j → ∃ g, ∀ b, P b → tag (coord b l)≠g

theorem missing {P : Nightsun.Family d} {i j : Fin d} (h : Omits P i j) :
    ∃ g : Fin d → Hue, ∀ l, l≠i → l≠j → ∀ b, P b → tag (coord b l)≠g l := by
  have s (l : Fin d) : ∃ a : Hue, l≠i → l≠j → ∀ b, P b → tag (coord b l)≠a := by
    by_cases v : l=i
    · exact ⟨0,fun n => (n v).elim⟩
    by_cases u : l=j
    · exact ⟨0,fun _ n => (n u).elim⟩
    obtain ⟨a,e⟩ := h l v u
    exact ⟨a,fun _ _ => e⟩
  exact ⟨fun l => Classical.choose (s l),fun l => Classical.choose_spec (s l)⟩

theorem interpolate {P : Nightsun.Family d} {i j : Fin d}
    (h : Omits P i j) (t : Tariff d) (f : ∀ l, Fair (t l)) :
    ∃ z : Weights d, ∀ b, P b → rest i j (values z b)=rest i j (outside b t) := by
  obtain ⟨g,y⟩ := missing h
  have e (l : Fin d) := realize (t l) (f l) (g l)
  refine ⟨fun l => Classical.choose (e l),?_⟩
  intro b m
  apply rest_eq
  intro l p q
  exact Classical.choose_spec (e l) _ (y l p q b m)

end Ternary.Scarletjay
