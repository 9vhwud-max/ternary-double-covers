import Ternary.HookbillRate

/-! Transporting an entire class of projected lists. -/
namespace Ternary.Kingquail
open Lower Chart
set_option maxHeartbeats 6030000
set_option maxRecDepth 6036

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

variable {U : List (Box k) → Prop}

/-- Transfer to an even group of the chosen class, not necessarily Ready. -/
def FitsRate (r : Frame d k) (w : Window d) (U : List (Box k) → Prop)
    (C : List (Box d)) : Prop :=
  ∃ X : List (Box k), (Even X ∧ U X) ∧ ∀ x,
    bit C (plug r w x)=bit X x ∧
    charge C (plug r w x)=charge X x ∧ flag C (plug r w x)=flag X x

theorem fitted_face (h : Prescribed e A) (g : Even A) (u : U [])
    (l : Reaches r w e → Within r e ∧ U (A.map (trim r))) :
    FitsRate r w U A := by
  by_cases a : Reaches r w e
  · obtain ⟨s,y⟩ := l a
    have h' := wider_assignment r h
    have p := wider_shape s
    have t := outer_active s a
    refine ⟨A.map (trim r),⟨even_trim p h' g,y⟩,fun x =>
      ⟨bit_on p h' t x,?_,first_on p t h' x⟩⟩
    rw [cut_marks,all_kept p h' t]
  refine ⟨[],⟨(sound_nil _).1,u⟩,fun x => ?_⟩
  have z : ¬Shadow e (plug r w x) := fun b => a ⟨x,b⟩
  rw [bit_off h g z,charge_off h z,first_off h z]
  simp [bit,charge,total,flag]

theorem recover (V : List (List (Box d))) (M : List (Box d))
    (h : ∀ C∈V, FitsRate r w U C) :
    ∃ Y : List (List (Box k)), (Solid Y ∧ ∀ C∈Y, U C) ∧ ∀ x,
      points V M (plug r w x)=points Y (cutList r w M) x ∧
      funds V M (plug r w x)=funds Y (cutList r w M) x ∧
      demand V (plug r w x)=demand Y x := by
  induction V with
  | nil =>
    refine ⟨[],by simp [Solid],fun x => ?_⟩
    have a := cut_marks r w M x
    exact ⟨congrArg (0+·) a,congrArg (0+·) a,rfl⟩
  | cons C V ih =>
    obtain ⟨D,⟨s,v⟩,t⟩ := h C List.mem_cons_self
    obtain ⟨Y,⟨s',v'⟩,j⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨D::Y,⟨?_,?_⟩,fun x => ?_⟩
    · intro L l
      rcases List.mem_cons.mp l with rfl|a
      · exact s
      exact s' L a
    · intro L l
      rcases List.mem_cons.mp l with rfl|a
      · exact v
      exact v' L a
    obtain ⟨i,u,z⟩ := j x
    obtain ⟨a,b,c⟩ := t x
    unfold points at i
    unfold funds at u
    unfold demand at z
    simp only [points,funds,demand,total_cons,a,b,c]
    omega

end Ternary.Kingquail
