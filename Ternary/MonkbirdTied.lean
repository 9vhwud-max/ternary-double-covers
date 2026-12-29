import Ternary.MonkbirdTargets

/-! A common external star prolongs hotness inside the actual unmarked pressure graph. -/
namespace Ternary.Monkbird
open Lower Chart
set_option maxHeartbeats 3340000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
/-- All assigned axes stay in a prescribed closed set. -/
def Inside (R : Fin d → Prop) (X : Path (Fin d)) :=
  ∀ v, v∈X → R v.1 ∧ v.2=none

def Closed (A M : List (Box d)) (R : Fin d → Prop) :=
  ∀ i, R i → ∀ k, Monkbird.Arrow A M i k → R k

theorem tied (r : Bullfinch.Stress A M) (s : Valid X) (t : Hot A M X)
    (f : Free X i) (e : ∀ w, Trouble A M X w → axis w i=none) :
    Hot A M ((i,none)::X) := by
  have y (v : Fin 3) : ¬Warm A M ((i,some v)::X) := by
    intro c
    obtain ⟨w,b⟩ := loss r (valid_more s f _) (by simp) c
    have a : axis w i=some v := b.1 _ List.mem_cons_self
    rw [e _ (letter b)] at a
    contradiction
  have z : price A M X+3≤Crossbill.due A X := t
  have a := due_split s f A
  have b := Crossbill.split A M X i
  have u := y 0;have v := y 1;have w := y 2
  simp only [Greylag.four,Warm] at a b u v w
  change price A M _+3≤Crossbill.due A _
  omega

theorem star_path {R : Fin d → Prop} {X : Path (Fin d)}
    (r : Bullfinch.Stress A M) (p : Closed A M R) (s : Valid X) (b : X≠[])
    (t : Hot A M X) (a : Inside R X) :
    ∃ Y, Valid Y ∧ Hot A M Y ∧ Inside R Y ∧ (∀ v, v∈X → v∈Y) ∧
      ∀ k, Free Y k → ∃ w, Trouble A M Y w ∧ axis w k≠none := by
  by_cases m : ∃ i, Free X i ∧ ∀ w, Trouble A M X w → axis w i=none
  · obtain ⟨j,f,e⟩ := m
    obtain ⟨_,_,w,_,_,g,_⟩ := obstruction r s b t
    obtain ⟨_,i,c,q⟩ := reach g f (e _ g)
    have l := p i (a _ c).1 _ q
    have h : Inside R ((j,none)::X) := by
      intro y v
      rcases List.mem_cons.mp v with rfl|v
      · exact ⟨l,rfl⟩
      exact a y v
    obtain ⟨Y,v,u,k,n,z⟩ := star_path r p (valid_more s f none) (by simp) (tied r s t f e) h
    exact ⟨Y,v,u,k,fun y l => n y (List.mem_cons_of_mem _ l),z⟩
  refine ⟨X,s,t,a,fun _ f => f,?_⟩
  intro k f
  apply Classical.byContradiction
  intro g
  exact m ⟨k,f,fun w y => Classical.byContradiction (fun b => g ⟨w,y,b⟩)⟩
termination_by d-X.length
decreasing_by
  have := length_le (valid_more s f none)
  simp only [List.length_cons] at *
  omega

end Ternary.Monkbird
