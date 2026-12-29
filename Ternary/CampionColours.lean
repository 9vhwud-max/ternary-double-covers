import Ternary.TuracoRobust

/-! Every critical axis is tricoloured and gives a three- or four-way activation price. -/
namespace Ternary.Campion
open Lower Chart
set_option maxHeartbeats 3390000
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
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
open Tody
variable {J : List (Fin d)}
open Turaco
theorem colour (r : Critical A M) (i : Fin d) : Tri A i := by
  obtain ⟨w,h,_⟩ := Turaco.robust r (J:=[i]) (Q:=[]) (by simp) (by simp) (by simp)
  obtain ⟨k,m,p⟩ := Cattleegret.witness _ _ _ h.2.2
  obtain rfl := List.mem_singleton.mp m
  cases d with
  | zero => exact Fin.elim0 k
  | succ d =>
    obtain ⟨x,a⟩ := peel w k
    rw [p.1] at a
    subst w
    obtain ⟨e,t⟩ := (Weka.exact_test r.even x k).mp p
    intro v
    obtain ⟨b,y,f,_⟩ := colour_live r.even e t v
    exact ⟨b,y,f⟩

theorem letter (r : Critical A M) (i : Fin d) (v : Fin 3) :
    0<mass id A [(i,some v)] := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [show [(i,some v)]=(i,some v)::relabel (old i) [] from rfl,mass_cut,mass_empty]
    exact fixed_positive (colour r i) v

theorem single (r : Critical A M) (i : Fin d) :
    2*2^d+3+unit (Solo A i) ≤
      Greylag.four (fun u => Crossbill.due A [(i,u)]) := by
  have v : unit (Solo A i) ≤ unit (0<mass id A [(i,none)]) :=
    Rosella.monotone Greatauk.live_axis
  have h := i.isLt
  have t : 2^d=2*2^(d-1) := by
    conv => lhs;rw [show d=d-1+1 by omega,Nat.pow_succ,Nat.mul_comm]
  unfold Crossbill.due Crossbill.flag
  simp only [Greylag.four,List.length_singleton,yes (letter r i _)]
  omega

theorem payback (Q : List (Box d)) (i : Fin d) :
    Greylag.four (fun u => Turaco.credit Q [(i,u)])+mass id Q [(i,none)]=2*Q.length := by
  have t := mass_sum id Q [] i
  rw [mass_empty] at t
  have a : Trogon.Starred [(i,none)] := ⟨i,List.mem_cons_self⟩
  have e (v : Fin 3) : ¬Trogon.Starred [(i,some v)] := by simp [Trogon.Starred]
  simp only [Greylag.four,Turaco.credit,ite_eq_left a,ite_eq_right (e _)] at t ⊢
  omega

end Ternary.Campion
