import Ternary.WoodsnipePair

/-! Every binary column sum involving a mixed axis tolerates gap plus three deletions. -/
namespace Ternary.Woodsnipe
open Lower Chart
set_option maxHeartbeats 3420000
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
variable {n : Nat} {K : List (Fin o)}
variable {k l : Fin d}
theorem root (r : Critical A M) (b : Solo A i) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) : Turaco.gap A M+4≤Q.length := by
  obtain ⟨H,h,p,_⟩ := Campion.last s m
  have w : Shields A M Q (H++[i]) := by
    intro x a
    exact q x ⟨a.1,a.2.1,by rw [Campion.perm p];exact a.2.2⟩
  have a := r.small
  have c := Campion.two_extra r s m b q
  have z : 4≤cost A (M++Q) [] → Turaco.gap A M+4≤Q.length := by
    unfold cost Crossbill.price Turaco.gap
    rw [mass_empty,mass_empty,List.length_append,List.length_nil,Nat.sub_zero]
    omega
  cases H with
  | nil =>
    have y := Campion.one r (i:=i) (Q:=Q) w
    have t := Firefinch.limit Q [(i,none)]
    rw [yes b] at y
    omega
  | cons k H =>
    have u : k≠i := fun v => (List.nodup_cons.mp h).1 (by simp [v])
    apply z
    cases H with
    | nil =>
      have := pair r b u w
      omega
    | cons l H =>
      have y : l≠i := fun v => (List.nodup_cons.mp (List.nodup_cons.mp h).2).1 (by simp [v])
      have v : k≠l := fun t => (List.nodup_cons.mp h).1 (by simp [t])
      exact three (table r h (by simp) w) r b (by simp) (by simp) (by simp) u.symm y.symm v

theorem deletion (r : Critical A M) (s : J.Nodup) (m : i∈J) (b : Solo A i)
    (z : Q.length≤Turaco.gap A M+3) :
    ∃ w, Odd A M J w ∧ Active.count Q w=0 := by
  apply Classical.byContradiction
  intro t
  have q : Shields A M Q J := fun w e => Nat.pos_of_ne_zero fun h => t ⟨w,e,h⟩
  have := root r b s m q
  omega

end Ternary.Woodsnipe
