import Ternary.KingquailRecover

/-! A rate on projected lists need not assume the projected mixed equation. -/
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

theorem face_rate (l : ∀ x, 1≤points V M x)
    (t : Rate p q U) (h : ∀ C∈V, FitsRate r w U C) :
    view r w (ask p q V)≤view r w (offer p V M) := by
  obtain ⟨Y,⟨s,v⟩,j⟩ := recover V M h
  let P := cutList r w M
  have a (x) : 1≤points Y P x := by
    rw [←(j x).1];exact l _
  have f : (fun x => ask p q V (plug r w x))=ask p q Y := by
    funext x
    have i := (j x).2.2
    unfold demand at i
    simp only [ask,Nat.add_left_cancel i]
  have g : (fun x => offer p V M (plug r w x))=offer p Y P :=
    funext (fun x => congrArg (p*·) (j x).2.1)
  unfold view
  rw [f,g]
  exact (price_iff p q Y P).mpr (t Y P s v a)

theorem by_template (l : ∀ x, 1≤points V M x) (s : Solid V)
    (t : Rate p q U) (u : U [])
    (h : ∀ C∈V, ∃ e, Prescribed e C ∧
      (Reaches r w e → Within r e ∧ U (C.map (trim r)))) :
    view r w (ask p q V)≤view r w (offer p V M) := by
  apply face_rate l t
  intro C m
  obtain ⟨e,b,n⟩ := h C m
  exact fitted_face b (s C m) u n

end Ternary.Kingquail
