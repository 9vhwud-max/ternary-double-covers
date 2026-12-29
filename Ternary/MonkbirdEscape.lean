import Ternary.CrossbillBranches

/-! At a last hot assignment no free axis is starred in all actual external losses. -/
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
theorem room (h : Hot A M X) : X.length+2≤d := by
  have b : unit (0<mass id A X)≤1 := by unfold unit;split <;> decide
  unfold Hot at h
  by_cases e : 0<mass id A X
  · have a : 3≤2^(d-X.length) := by omega
    by_cases y : d-X.length=0
    · rw [y] at a;omega
    by_cases z : d-X.length=1
    · rw [z] at a;omega
    omega
  rw [no e] at h
  by_cases y : d-X.length=0
  · rw [y] at h;omega
  by_cases z : d-X.length=1
  · rw [z] at h;omega
  omega

theorem top (c : Crown A M X) :
    due A X=price A M X+3 ∨ due A X=price A M X+4 := by
  have a := room c.hot
  obtain ⟨i,b⟩ := can_grow (X:=X) (by omega)
  have t := Crossbill.ceiling c b
  have m : price A M X+3≤due A X := c.hot
  omega

theorem loss (r : Bullfinch.Stress A M) (s : Valid X) (b : X≠[]) (u : Warm A M X) :
    ∃ w, Trouble A M X w := by
  have y := Crake.necessity s r.even r.below b (by decide : 1≤1) (supplied r.tests X)
    (by unfold Warm Crossbill.price Crossbill.due Crossbill.flag at u;omega)
  obtain ⟨w,a,t,v⟩ := y
  exact ⟨w,a,t.resolve_left (by decide),v⟩

theorem letter {v : Fin 3} {w : Window d} (t : Trouble A M ((i,some v)::X) w) :
    Trouble A M X w := by
  obtain ⟨a,⟨k,f,y⟩,b⟩ := t
  have e : k≠i ∧ Free X k := by simpa [Free] using f
  exact ⟨fun _ z => a _ (List.mem_cons_of_mem _ z),⟨_,e.2,y⟩,b⟩

theorem escapes (r : Bullfinch.Stress A M) (c : Crown A M X) (f : Free X i) :
    ∃ w, Trouble A M X w ∧ axis w i≠none := by
  obtain ⟨v,t,_⟩ := Crossbill.branches c f
  obtain ⟨w,b⟩ := loss r (valid_more c.valid f _) (by simp) t
  exact ⟨w,letter b,by rw [show axis w i=some v from b.1 _ List.mem_cons_self];simp⟩

end Ternary.Monkbird
