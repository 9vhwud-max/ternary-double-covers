import Ternary.SharpwingAnchor

/-! Integrating a local test over an ordered atlas. -/
namespace Ternary.Sharpwing
open Lower Chart
set_option maxHeartbeats 6050000
set_option maxRecDepth 6056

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

theorem verify (a : Assigned T V) (s : Solid V) (l : ∀ x, 1≤points V M x)
    (h : Atlas p q T Z P) : Checks (ask p q V) (offer p V M) Z P := by
  induction Z generalizing P with
  | nil =>
    rw [Atlas] at h
    rw [Checks]
    exact fun w b => outside_rate (assigned_suitable a) s l (h w b)
  | cons e Z ih =>
    rw [Atlas] at h
    obtain ⟨⟨k,r,u,f⟩,t⟩ := h
    rw [Checks]
    exact ⟨⟨k,r,u,fun w b y => paid_face a s l (f w b y)⟩,ih t⟩

theorem atlas_bound (a : Assigned T V) (s : Solid V) (l : ∀ x, 1≤points V M x)
    (z : Cascade Z) (h : Atlas p q T Z (fun _ => True)) :
    p*2^d+q*Greylag.groups V≤p*(V.flatten.length+M.length) :=
  collect_rate z (verify a s l h)

theorem mixed_atlas (m : Mixed V.flatten M) (s : Solid V) (a : Assigned T V)
    (z : Cascade Z) (h : Atlas p q T Z (fun _ => True)) :
    p*2^d+q*Greylag.groups V≤p*(V.flatten.length+M.length) :=
  atlas_bound a s (all_paid m s) z h

end Ternary.Sharpwing
