import Ternary.RufftailSimultaneous

/-! Comparing the actual relaxed restrictions without constructing a dependent frame. -/
namespace Ternary.Lancebill
open Lower Chart
set_option maxHeartbeats 6090000
set_option maxRecDepth 6096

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

variable {g : Sheet d}

def profile (r : Frame d k) (f : Sheet d) := Roller.relax (insideForm r f)

def singletonAt : Option Side → Option Side
  | some (.one x) => some (.one x)
  | _ => none

def sameOn : {d : Nat} → Sheet d → Sheet d → Sheet d → Bool
  | 0, _, _, _ => true
  | _+1, e, f, g =>
      (e.1.isSome || decide (singletonAt f.1=singletonAt g.1)) && sameOn e.2 f.2 g.2

theorem sameOn_iff (a : Shape r e) :
    sameOn e f g=true ↔ profile r f=profile r g := by
  induction r with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | lock r ih =>
    have b : e.1.isSome=true := by
      cases c : e.1 with
      | none => exact False.elim (a.1 c)
      | some _ => rfl
    rw [sameOn,b,Bool.true_or,Bool.true_and,ih a.2];rfl
  | pass r ih =>
    rw [sameOn,a.1,Bool.and_eq_true_iff,ih a.2]
    have h (x) : profile (.pass r) x=(singletonAt x.1,profile r x.2) := by
      obtain ⟨t,x⟩ := x
      cases t with
      | none => rfl
      | some s => cases s <;> rfl
    rw [h f,h g]
    simp only [Option.isSome_none,Bool.false_or,decide_eq_true_eq]
    constructor
    · rintro ⟨b,c⟩
      rw [b,c]
    intro i
    exact ⟨congrArg Prod.fst i,congrArg Prod.snd i⟩

def omitClass (e f : Sheet d) (Z : List (Sheet d)) :=
  Z.filter (fun g => !sameOn e f g)

theorem omit_iff (a : Shape r e) :
    g∈omitClass e f Z ↔ g∈Z ∧ profile r f≠profile r g := by
  rw [omitClass,List.mem_filter,Ne,←sameOn_iff a]
  exact and_congr Iff.rfl (by cases sameOn e f g <;> decide)

end Ternary.Lancebill
