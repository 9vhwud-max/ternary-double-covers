import Ternary.WoodsnipeDelete

/-! The entire letter surplus and original gap are payable at every selected star. -/
namespace Ternary.Fairybird
open Lower Chart
set_option maxHeartbeats 3430000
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
open Woodsnipe
/-- Letter excess in the original lists, before any boxes are used for deletion. -/
noncomputable def spare (A M : List (Box d)) (i : Fin d) (v : Fin 3) :=
  Crossbill.price A M [(i,some v)]-(2^(d-1)+1)

noncomputable def rent (A M : List (Box d)) (i : Fin d) :=
  2*Turaco.gap A M+3+spare A M i 0+spare A M i 1+spare A M i 2

theorem letter (r : Critical A M) (i : Fin d) (v : Fin 3) :
    Crossbill.price A M [(i,some v)]=2^(d-1)+1+spare A M i v := by
  have t := Turaco.plain r (X:=[(i,some v)]) (by simp [Valid]) (by simp) (by simp [Trogon.Starred])
  unfold Crossbill.due Crossbill.flag at t
  rw [List.length_singleton,yes (Campion.letter r i v)] at t
  unfold spare
  omega

theorem star (r : Critical A M) (i : Fin d) :
    Crossbill.price A M [(i,none)]+rent A M i=2^(d-1) := by
  have h := Crossbill.split A M [] i
  have t : Crossbill.price A M []=A.length+M.length := by
    rw [Crossbill.price,mass_empty,mass_empty]
  rw [t,Greylag.four,letter r,letter r,letter r] at h
  have z : 2^d=2*2^(d-1) := by
    have : 0<d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    conv => lhs;rw [show d=d-1+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have := r.small
  unfold rent Turaco.gap
  omega

theorem rent_le (A M : List (Box d)) (i : Fin d) : 2*Turaco.gap A M+3≤rent A M i := by
  unfold rent;omega

theorem bill (r : Critical A M) (s : J.Nodup) (m : i∈J) (q : Shields A M Q J) :
    mass id Q [(i,none)]=rent A M i+cost A (M++Q) [(i,none)] := by
  have y := separate (table r s (List.ne_nil_of_mem m) q)
    (add (Woodsnipe.empty s) m (by simp [Free]) none)
  have z := star r i
  unfold Crossbill.price at y z
  rw [mass_cat,List.length_singleton] at y
  omega

end Ternary.Fairybird
