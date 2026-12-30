import Ternary.PygmyowlTags

/-! Common rates with no loss constant per face. -/
namespace Ternary.Pygmyowl
open Lower Chart
set_option maxHeartbeats 6040000
set_option maxRecDepth 6046

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird
open Silvercap
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}
open Hookbill
open Kingquail

theorem four_local (s : Solid V) (h : Roller.Tags Z V)
    (l : ∀ x, 1≤points V M x) (a : Z.length≤4) :
    2^d+Greylag.groups V≤Greylag.size V M :=
  tagged_price s h l (Roller.four_cold _ (Roller.plain_list Z) (by simpa using a))

theorem four_rate (a : Z.length≤4) : Rate 1 1 (Tagged Z) := by
  intro V M s h l
  simpa only [Nat.one_mul] using four_local s h l a

theorem fifth_local (s : Solid V) (h : Roller.Tags Z V)
    (l : ∀ x, 1≤points V M x) (a : Z.length≤5) :
    5*2^d+2*Greylag.groups V≤5*Greylag.size V M := by
  by_cases j : Greylag.groups V≤4
  · obtain ⟨W,t,u⟩ := Roller.collect h
    have := four_local s t l (by omega)
    omega
  have := tagged_price s h l
    (Roller.five_cold _ (Roller.plain_list Z) (by simpa using a))
  omega

theorem fifth_rate (a : Z.length≤5) : Rate 5 2 (Tagged Z) :=
  fun _ _ s h l => fifth_local s h l a

end Ternary.Pygmyowl
