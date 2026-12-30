import Ternary.DaggerbillRelabel

/-! Two different outcomes according to the order of a conflicting pair. -/
namespace Ternary.Barbtail
open Lower Chart
set_option maxHeartbeats 6240000
set_option maxRecDepth 6246

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail
open Greenbreast
open Bluebreast
open Greycap
open Thrushlet
open Flamefinch
open Pearleye
open Peregrinus
open Blueplume
open Feathertail
open Forestking
open Ashwing
open Daggerbill

theorem one_equal {α : Type} {L : List α} {x y : α}
    (h : L.length≤1) (i : x∈L) (j : y∈L) : x=y := by
  cases L with
  | nil => contradiction
  | cons a L =>
    have : L=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h;omega)
    subst L
    exact (List.mem_singleton.mp i).trans (List.mem_singleton.mp j).symm

theorem first_distinct (b : Conflict e f) (v : f∈e::Z) :
    ¬Width 1 (e::Z) := by
  intro h
  rw [Width] at h
  obtain ⟨w,u,y⟩ := (touches_iff e f).mp b.1
  obtain ⟨k,R,s⟩ := frame_of e
  obtain ⟨x,t⟩ := representative R w
  obtain ⟨L,c,g⟩ := h.1 s w u
  have i := g e List.mem_cons_self ⟨x,by rw [t];exact u⟩
  have j := g f v ⟨x,by rw [t];exact y⟩
  have q := (Lancebill.sameOn_iff (f:=e) (g:=f) s).mpr (one_equal c i j)
  rw [b.2.2.1] at q
  contradiction

theorem other_first (b : Conflict e f) (v : e∈Z) : ¬Cascade (f::Z) := by
  intro h
  obtain ⟨w,u,y⟩ := (touches_iff e f).mp b.1
  have j := (touches_iff f e).mpr ⟨w,y,u⟩
  have t := (permits_iff f e).mpr ((List.pairwise_cons.mp h).1 e v)
  simp [permits,j,b.2.2.2] at t

end Ternary.Barbtail
