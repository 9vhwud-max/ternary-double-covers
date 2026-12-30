import Ternary.LancebillEliminate

/-! A witness search for simultaneous distinct profiles. -/
namespace Ternary.Kitefinch
open Lower Chart
set_option maxHeartbeats 6100000
set_option maxRecDepth 6106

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

theorem more (f : Sheet d) :
    Together r w e (f::T) ↔ Together r w e T ∧ Reaches r w f := by
  simp only [Together,List.forall_mem_cons]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

/-- Choose n+1 mutually distinct projected profiles. Only the final
    list has to be checked for simultaneous reachability. -/
def excess (e : Sheet d) : Nat → List (Sheet d) → List (Sheet d) → Bool
  | 0, T, Z => Z.any (fun f => joint e (f::T))
  | n+1, T, Z => Z.any (fun f => excess e n (f::T) (omitClass e f Z))

theorem excess_iff (a : Shape r e) (n : Nat) (T Z : List (Sheet d)) :
    excess e n T Z=true ↔ ∃ w, Together r w e T ∧ ¬Few n Z r w := by
  induction n generalizing T Z with
  | zero =>
    rw [excess,List.any_eq_true]
    constructor
    · rintro ⟨f,m,y⟩
      obtain ⟨w,u⟩ := (joint_iff a _).mp y
      obtain ⟨t,v⟩ := (more _).mp u
      exact ⟨w,t,fun b => zero_few.mp b ⟨f,m,v⟩⟩
    rintro ⟨w,t,z⟩
    have b : ∃ f∈Z, Reaches r w f := Classical.byContradiction
      (fun h => z (zero_few.mpr h))
    obtain ⟨f,m,y⟩ := b
    exact ⟨f,m,(joint_iff a _).mpr ⟨w,(more _).mpr ⟨t,y⟩⟩⟩
  | succ n ih =>
    rw [excess,List.any_eq_true]
    constructor
    · rintro ⟨f,m,y⟩
      obtain ⟨w,u,z⟩ := (ih _ _).mp y
      obtain ⟨t,v⟩ := (more _).mp u
      exact ⟨w,t,fun b => z ((class_step a).mp b f m v)⟩
    rintro ⟨w,t,z⟩
    apply Classical.byContradiction
    intro h
    apply z
    apply (class_step a).mpr
    intro f m v
    apply Classical.byContradiction
    intro b
    exact h ⟨f,m,(ih _ _).mpr ⟨w,(more _).mpr ⟨t,v⟩,b⟩⟩

end Ternary.Kitefinch
