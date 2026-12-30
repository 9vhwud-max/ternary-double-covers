import Ternary.KitefinchWidth

/-! A directional test for every ordered overlap. -/
namespace Ternary.Thrushlet
open Lower Chart
set_option maxHeartbeats 6110000
set_option maxRecDepth 6116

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
open Rockpigeon
open Paintedwing
variable {n : Nat}
open Rufftail
open Lancebill
open Kitefinch

def encloses : {d : Nat} → Sheet d → Sheet d → Bool
  | 0, _, _ => true
  | _+1, e, f => (f.1.isSome || e.1.isNone) && encloses e.2 f.2

theorem encloses_iff (a : Shape r f) :
    encloses e f=true ↔ Sweeps r e := by
  induction r with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | lock r ih =>
    have b : f.1.isSome=true := by
      cases c : f.1 with
      | none => exact False.elim (a.1 c)
      | some _ => rfl
    rw [encloses,b,Bool.true_or,Bool.true_and,ih a.2]
    rfl
  | pass r ih =>
    rw [encloses,a.1,Bool.and_eq_true_iff,ih a.2,Sweeps]
    cases e.1 <;> simp

def permits (e f : Sheet d) := !touches e f || encloses e f

theorem permits_iff (e f : Sheet d) : permits e f=true ↔ Before e f := by
  unfold permits
  constructor
  · intro a k r p w y z
    have h := (touches_iff e f).mpr ⟨w,z,y⟩
    exact (encloses_iff p).mp (by simpa [h] using a)
  intro a
  cases h : touches e f with
  | false => rfl
  | true =>
    obtain ⟨w,z,y⟩ := (touches_iff e f).mp h
    obtain ⟨k,r,p⟩ := frame_of f
    simpa using (encloses_iff p).mpr (a p w y z)

def oriented : List (Sheet d) → Bool
  | [] => true
  | e::Z => Z.all (permits e) && oriented Z

theorem oriented_iff (Z : List (Sheet d)) : oriented Z=true ↔ Cascade Z := by
  induction Z with
  | nil => exact ⟨fun _ => List.Pairwise.nil,fun _ => rfl⟩
  | cons e Z ih =>
    unfold Cascade at *
    rw [oriented,Bool.and_eq_true_iff,List.all_eq_true,ih,List.pairwise_cons]
    simp only [permits_iff]

end Ternary.Thrushlet
