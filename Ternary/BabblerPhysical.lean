import Ternary.BabblerCharge

/-! Simultaneous exclusion of all seven-unit leaves near the five-axis floor. -/
namespace Ternary.Babbler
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
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

variable {G : List (List (Box 5))} {P : List (Box 5)}

theorem physical (h : Mixed G.flatten P) (e : Solid G) (p : ∀ C∈G, Panel C)
    (n : both G bit P≤7) :
    34+groups G≤G.flatten.length+P.length := by
  obtain ⟨x,y⟩ := actual h e p
  have := charge x y n
  have := Nighthawk.refund h e p
  omega

theorem joint (h : Mixed G.flatten P) (e : Solid G) (p : ∀ C∈G, Panel C) :
    48+groups G≤G.flatten.length+P.length+2*both G bit P := by
  by_cases q : both G bit P≤7
  · have n := physical h e p q
    obtain ⟨x,y⟩ := actual h e p
    have l : 7≤both G bit P :=
      bare (branch_good (branch_good (start_good x) none) none)
        (branch_cover (branch_cover y none) none)
    omega
  have := Raven.five_panels h e p
  omega

theorem every_order (h : Mixed G.flatten P) (e : Solid G) (p : ∀ C∈G, Panel C)
    (n : G.flatten.length+P.length≤33+groups G) (R : Order 5) :
    8≤both (orderGroups R G) bit (P.map (reorder R.read)) := by
  have y := joint (ordered_mixed R h) (ordered_solid R h e) (ordered_panels R p)
  obtain ⟨a,b⟩ := ordered_cost R G
  rw [a,b,List.length_map] at y
  omega

theorem pressure32 (h : Mixed G.flatten P) (e : Solid G) (p : ∀ C∈G, Panel C)
    (n : G.flatten.length+P.length≤33+groups G) :
    32≤2*(Railbird.base G (lower bit none)+(crop none P).length)+hits G (lower bit none) := by
  obtain ⟨x,y⟩ := actual h e p
  have b := joint h e p
  have a : 8≤Railbird.base G (lower (lower bit none) none)+(crop none (crop none P)).length :=
    show 8≤both G bit P by omega
  have c := branch_good (start_good x) none
  have t := branch_cover y none
  have v (r : Fin 3) := safe (branch_good c (some r)) (branch_cover t _)
    (clean_letter (star_clean x) r)
  rw [←tariffs,Greylag.four]
  have := v 0;have := v 1;have := v 2;omega

end Ternary.Babbler
