import Ternary.GreataukThree

/-! Each mixed axis has hot price and a three-symbol obstruction on another coordinate. -/
namespace Ternary.Greatauk
open Lower Chart
set_option maxHeartbeats 3320000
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
theorem live_axis (v : Solo A i) : 0<mass id A [(i,none)] := by
  obtain ⟨a,h,y,g⟩ := v
  apply Cisticola.visible
  refine ⟨read id a,⟨a,h,rfl⟩,?_⟩
  intro r t
  obtain rfl := List.mem_singleton.mp t
  change shows none (axis a i)=1
  rw [g];exact (by decide : ∀ v, shows none (.one v)=1) y

theorem hot_axis (r : Bullfinch.Stress A M) (v : Solo A i) : Hot A M [(i,none)] := by
  let s := (List.finRange d).filter fun k => decide (Solo A k)
  have t (k) : k∈s ↔ Solo A k := by simp [s]
  have m : i∈s := (t i).mpr v
  have h : Malkoha.Cohort A s := ⟨List.length_pos_of_mem m,
    List.filter_sublist.nodup (List.nodup_finRange d),fun k a => (t k).mp a,
    fun _ _ j g => (t j).mpr (joint_solo (Weka.to_joint r.even g))⟩
  obtain ⟨k,a⟩ := List.mem_iff_get.mp m
  obtain ⟨q,b⟩ := Bullfinch.simultaneous r (Malkoha.block h) (fun j => h.mixed _ (s.get_mem j))
  have z := Goldeneye.discount b k
  have w := Honeysucker.shift q (X:=[(k,none)]) (by simp [Valid])
  have g : relabel s.get [(k,none)]=[(i,none)] := by
    change [(s.get k,none)]=_
    rw [a]
  rw [g,List.length_singleton] at w
  unfold Hot
  rw [yes (live_axis v),List.length_singleton]
  omega

theorem every_axis (r : Bullfinch.Stress A M) (v : Solo A i) :
    ∃ k, k≠i ∧ Greatauk.Three (Trouble A M [(i,none)]) k := by
  obtain ⟨k,e,b⟩ := obstruction r (X:=[(i,none)]) (by simp [Valid]) (by simp) (hot_axis r v)
  exact ⟨k,by simpa [Free] using e,b⟩

end Ternary.Greatauk
