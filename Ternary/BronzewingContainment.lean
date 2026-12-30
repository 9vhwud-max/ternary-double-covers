import Ternary.SharpwingAtlas

/-! Earlier shadows contain the later directions, not conversely. -/
namespace Ternary.Bronzewing
open Lower Chart
set_option maxHeartbeats 6060000
set_option maxRecDepth 6066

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
open Pygmyowl
variable {T : List (Sheet d)} {P : Window d → Prop}
open Sharpwing

variable {j : Nat} {s : Frame d j}

theorem turn (a : Shape r e) (b : Shape s f) (c : Sweeps s e) : Within r f := by
  induction r generalizing j with
  | nil => trivial
  | lock r ih =>
    cases s with
    | lock s => exact ⟨b.1,ih a.2 b.2 c⟩
    | pass s => exact False.elim (a.1 c.1)
  | pass r ih =>
    cases s with
    | lock s => exact ih a.2 b.2 c
    | pass s => exact ih a.2 b.2 c.2

theorem within_self (a : Shape r e) : Within r e := by
  induction r with
  | nil => trivial
  | lock r ih => exact ⟨a.1,ih a.2⟩
  | pass r ih => exact ih a.2

theorem contained (h : Cascade (e::Z)) (a : Shape r e) (m : f∈e::Z)
    (y : Shadow e w) (z : Reaches r w f) : Within r f := by
  rcases List.mem_cons.mp m with rfl|t
  · exact within_self a
  obtain ⟨j,s,b⟩ := frame_of f
  obtain ⟨x,c⟩ := z
  exact turn a b ((List.pairwise_cons.mp h).1 f t b _ c ((shadow_fixed a w x).mpr y))

def Pending (T Z : List (Sheet d)) (P : Window d → Prop) :=
  ∀ w, P w → ∀ f∈T, Shadow f w → f∈Z

theorem advance_region (t : Pending T (e::Z) P) :
    Pending T Z (fun w => P w ∧ ¬Shadow e w) := by
  intro w v f m b
  rcases List.mem_cons.mp (t w v.1 f m b) with rfl|a
  · exact False.elim (v.2 b)
  exact a

end Ternary.Bronzewing
