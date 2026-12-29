import Ternary.JackalhawkFixed

/-! Only two cut profiles at order six outside a constant column. -/
namespace Ternary.Jackalhawk
open Lower Chart
set_option maxHeartbeats 4790000
set_option maxRecDepth 4796

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch

theorem size_three (h : CometCore.Twice G) (z : Solid G) (e : G.length=6)
    (w : orders G x=3) (y : Option (Fin 3)) : orders G y=3 := by
  have v (t : Option (Fin 3)) : 3≤orders G t := by
    have := minimum h z t
    have := force_all h z w t
    omega
  have t := twice_length G
  have := v none
  have := v (some 0)
  have := v (some 1)
  have := v (some 2)
  cases y with
  | none => omega
  | some i =>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with r|r|r <;> subst i <;> omega

theorem census (h : CometCore.Twice G) (z : Solid G) (e : G.length=6) (n : ¬Fixed G) :
    (∀ x, orders G x=3) ∨ ∃ x, orders G x=0 ∧ ∀ y, x≠y → orders G y=4 := by
  by_cases t : ∃ x, orders G x=3
  · obtain ⟨x,w⟩ := t
    exact .inl (size_three h z e w)
  have u (x) : orders G x=0 ∨ 4≤orders G x := by
    have a : orders G x≠3 := fun i => t ⟨x,i⟩
    have := minimum h z x
    omega
  have w := twice_length G
  have := u none
  have := u (some 0)
  have := u (some 1)
  have := u (some 2)
  have p : ∃ x, orders G x=0 := by
    by_cases v : orders G none=0
    · exact ⟨none,v⟩
    by_cases f : orders G (some 0)=0
    · exact ⟨_,f⟩
    by_cases g : orders G (some 1)=0
    · exact ⟨_,g⟩
    exact ⟨some 2,by omega⟩
  obtain ⟨x,b⟩ := p
  have r (y) (j : x≠y) : 4≤orders G y :=
    (u y).resolve_left (fun f => n (fixed_of_two (by omega) j b f))
  refine .inr ⟨x,b,?_⟩
  have q (y) : x=y ∨ 4≤orders G y := by
    by_cases v : x=y
    · exact .inl v
    exact .inr (r y v)
  have := q none
  have := q (some 0)
  have := q (some 1)
  have := q (some 2)
  intro y f
  cases y with
  | none => grind
  | some i =>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with g|g|g <;> subst i <;> grind

end Ternary.Jackalhawk
