import Ternary.RufftailReach

/-! Column test for simultaneous reachability. -/
namespace Ternary.Rufftail
open Lower Chart
set_option maxHeartbeats 6080000
set_option maxRecDepth 6086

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

def compatibleSlot (s : Option Side) (L : List (Option Side)) :=
  [none,some 0,some 1,some 2].any (fun u => allows s u && L.all (fun t => allows t u))

def joint : {d : Nat} → Sheet d → List (Sheet d) → Bool
  | 0, _, _ => true
  | _+1, e, T =>
      (e.1.isNone || compatibleSlot e.1 (T.map Prod.fst)) && joint e.2 (T.map Prod.snd)

theorem slot_iff (s : Option Side) (L : List (Option Side)) :
    compatibleSlot s L=true ↔ ∃ u, allows s u=true ∧ ∀ t∈L, allows t u=true := by
  simp only [compatibleSlot,List.any_eq_true,Bool.and_eq_true_iff,List.all_eq_true]
  constructor
  · rintro ⟨u,_,t⟩
    exact ⟨u,t⟩
  rintro ⟨u,t⟩
  refine ⟨u,?_,t⟩
  cases u with
  | none => exact List.mem_cons_self
  | some v =>
    rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;> simp

theorem joint_iff (h : Shape r e) (T : List (Sheet d)) :
    joint e T=true ↔ ∃ w, Together r w e T := by
  induction r with
  | nil =>
    exact ⟨fun _ => ⟨(),trivial,fun _ _ => ⟨(),trivial⟩⟩,fun _ => rfl⟩
  | lock r ih =>
    rw [joint,Bool.and_eq_true_iff,ih h.2]
    have z : e.1.isNone=false := by
      cases c : e.1 with
      | none => exact False.elim (h.1 c)
      | some _ => rfl
    rw [z,Bool.false_or,slot_iff]
    constructor
    · rintro ⟨⟨u,a,b⟩,w,c,t⟩
      exact ⟨(u,w),⟨(permitted _ _).mp a,c⟩,fun f m =>
        (locked_reach _ _ _ f).mpr ⟨b _ (List.mem_map_of_mem m),t _ (List.mem_map_of_mem m)⟩⟩
    rintro ⟨⟨u,w⟩,⟨a,c⟩,l⟩
    refine ⟨⟨u,(permitted _ _).mpr a,?_⟩,w,c,?_⟩
    · intro b m
      obtain ⟨f,i,rfl⟩ := List.mem_map.mp m
      exact ((locked_reach _ _ _ f).mp (l f i)).1
    intro b m
    obtain ⟨f,i,rfl⟩ := List.mem_map.mp m
    exact ((locked_reach _ _ _ f).mp (l f i)).2
  | pass r ih =>
    rw [joint,Bool.and_eq_true_iff,ih h.2]
    simp only [h.1,Option.isNone_none,Bool.true_or,true_and]
    constructor
    · rintro ⟨w,c,t⟩
      exact ⟨(none,w),⟨(by intro s b; rw [h.1] at b; cases b),c⟩,fun f m =>
        (moving_reach _ _ _ f).mpr (t _ (List.mem_map_of_mem m))⟩
    rintro ⟨⟨u,w⟩,⟨_,c⟩,l⟩
    refine ⟨w,c,?_⟩
    intro b m
    obtain ⟨f,i,rfl⟩ := List.mem_map.mp m
    exact (moving_reach _ _ _ f).mp (l f i)

end Ternary.Rufftail
