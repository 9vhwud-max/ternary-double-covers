import Ternary.CrossbillCrown

/-! Two extremal child shortages in every direction of a last hot path. -/
namespace Ternary.Crossbill
open Lower Chart
set_option maxHeartbeats 3330000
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
theorem branches (c : Crown A M X) (f : Free X i) :
    ∃ v : Fin 3, Warm A M ((i,some v)::X) ∧
      ∃ u : Cut, u≠some v ∧ Warm A M ((i,u)::X) := by
  have a := sum_six c f
  have b := bound c f (some 0)
  have g := bound c f (some 1)
  have e := bound c f (some 2)
  have t := bound c f none
  rw [Greylag.four,Greylag.four] at a
  by_cases h : Warm A M ((i,some 0)::X)
  · refine ⟨0,h,?_⟩
    by_cases k : Warm A M ((i,some 1)::X)
    · exact ⟨some 1,by decide,k⟩
    by_cases l : Warm A M ((i,some 2)::X)
    · exact ⟨some 2,by decide,l⟩
    exact ⟨none,by decide,by unfold Warm at k l ⊢;omega⟩
  by_cases k : Warm A M ((i,some 1)::X)
  · refine ⟨1,k,?_⟩
    by_cases l : Warm A M ((i,some 2)::X)
    · exact ⟨some 2,by decide,l⟩
    exact ⟨none,by decide,by unfold Warm at h l ⊢;omega⟩
  unfold Warm at h k
  exact ⟨2,by unfold Warm;omega,none,by decide,by unfold Warm;omega⟩

theorem ceiling (c : Crown A M X) (f : Free X i) :
    due A X≤price A M X+4 := by
  have a := due_split c.valid f A
  have w := Crossbill.split A M X i
  have b := bound c f (some 0)
  have g := bound c f (some 1)
  have e := bound c f (some 2)
  have t := bound c f none
  simp only [Greylag.four] at a w
  omega

end Ternary.Crossbill
