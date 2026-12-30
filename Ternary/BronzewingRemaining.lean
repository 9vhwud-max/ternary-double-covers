import Ternary.BronzewingContainment

/-! Only labels on the remaining list can still contribute. -/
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

def Quote (p q : Nat) (Z : List (Sheet d)) (r : Frame d k) (w : Window d) :=
  ∃ U : List (Box k) → Prop, Rate p q U ∧ U [] ∧
    ∀ f∈Z, Reaches r w f → ∀ C, Starchaser.Fit (insideForm r f) C → U C

def Rolls (p q : Nat) : List (Sheet d) → Prop
  | [] => True
  | e::Z =>
    (∀ {k} {r : Frame d k}, Shape r e →
      ∀ w, Shadow e w → Quote p q (e::Z) r w) ∧ Rolls p q Z

theorem rolling (a : Cascade Z) (t : Pending T Z P) (u : Closed Z P)
    (v : Rolls p q Z) : Atlas p q T Z P := by
  induction Z generalizing P with
  | nil =>
    rw [Atlas]
    intro w i f m b
    exact List.not_mem_nil (t w i f m b)
  | cons e Z ih =>
    rw [Atlas]
    rw [Rolls] at v
    obtain ⟨k,r,b⟩ := frame_of e
    refine ⟨⟨k,r,b,?_⟩,ih (List.pairwise_cons.mp a).2
      (advance_region t) (remainder a u) v.2⟩
    intro w i h
    obtain ⟨U,l,n,c⟩ := v.1 b w h
    refine ⟨U,l,n,?_⟩
    intro f m y
    have o : f∈e::Z := by
      obtain ⟨x,z⟩ := y
      exact t _ ((u e List.mem_cons_self b w h x).mpr i) f m z
    exact ⟨contained a b o h y,c f o y⟩

theorem cascade_bound (m : Mixed V.flatten M) (s : Solid V) (h : Assigned Z V)
    (a : Cascade Z) (v : Rolls p q Z) :
    p*2^d+q*Greylag.groups V≤p*(V.flatten.length+M.length) := by
  apply mixed_atlas m s h a
  exact rolling a (fun _ _ _ u _ => u) (by intro _ _ _ _ _ _ _ _;rfl) v

end Ternary.Bronzewing
