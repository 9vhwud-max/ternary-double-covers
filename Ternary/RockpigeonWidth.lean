import Ternary.BronzewingRemaining

/-! Local width counts relaxed projections on a single face. -/
namespace Ternary.Rockpigeon
open Lower Chart
set_option maxHeartbeats 6070000
set_option maxRecDepth 6076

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
open Bronzewing

variable {n : Nat}

def Few (n : Nat) (Z : List (Sheet d)) (r : Frame d k) (w : Window d) :=
  ∃ L : List (Sheet k), L.length≤n ∧ ∀ f∈Z, Reaches r w f →
    Roller.relax (insideForm r f)∈L

def Width (n : Nat) : List (Sheet d) → Prop
  | [] => True
  | e::Z =>
    (∀ {k} {r : Frame d k}, Shape r e →
      ∀ w, Shadow e w → Few n (e::Z) r w) ∧ Width n Z

def Available (n p q : Nat) : Prop :=
  ∀ {j} (L : List (Sheet j)), L.length≤n → Rate p q (Tagged L)

theorem few_quote (a : Available n p q) (h : Few n Z r w) : Quote p q Z r w := by
  obtain ⟨L,t,z⟩ := h
  refine ⟨Tagged L,a L t,fun u => False.elim (u rfl),?_⟩
  intro f m y C b _
  exact ⟨_,z f m y,fun c i => Roller.relaxed (b c i)⟩

theorem rolls_of_width (a : Available n p q) (h : Width n Z) : Rolls p q Z := by
  induction Z with
  | nil => trivial
  | cons e Z ih =>
    rw [Width] at h
    rw [Rolls]
    refine ⟨?_,ih h.2⟩
    intro k r b w y
    exact few_quote a (h.1 b w y)

end Ternary.Rockpigeon
