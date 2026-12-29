import Ternary.CampionGroup

/-! A stronger mixed-column erasure threshold and individual pair-colour costs. -/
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
theorem one (r : Critical A M) (h : Shields A M Q [i]) :
    2*Turaco.gap A M+3+unit (Solo A i) ≤ mass id Q [(i,none)] := by
  have y := group r (J:=[i]) (by simp) (i:=i) (by simp) h
  rw [List.length_singleton,Nat.sub_self,Nat.pow_zero, Nat.one_mul,Nat.one_mul] at y
  have := r.small
  unfold Turaco.gap
  omega

theorem two_extra (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (a : Solo A i) (q : Shields A M Q J) :
    Turaco.gap A M+3≤Q.length := by
  have t := group r s m q
  rw [yes a] at t
  have z := Firefinch.limit Q [(i,none)]
  have h := r.small
  have y := minimum r s (List.ne_nil_of_mem m) q
  apply Nat.le_of_not_lt
  intro e
  unfold Turaco.gap at e y
  have v : 2*(A.length+(M.length+Q.length))≤2*2^d+3+1 := by omega
  have := Nat.mul_le_mul_left (2^(J.length-1)) v
  omega

theorem deletion (r : Critical A M) (s : J.Nodup) (m : i∈J) (a : Solo A i)
    (z : Q.length≤Turaco.gap A M+2) :
    ∃ w, Odd A M J w ∧ Active.count Q w=0 := by
  apply Classical.byContradiction
  intro y
  have v : Shields A M Q J := fun w e => Nat.pos_of_ne_zero fun b => y ⟨w,e,b⟩
  have := two_extra r s m a v
  omega

theorem column (r : Critical A M) (i : Fin d) (v : Fin 3) :
    2*Turaco.gap A M+3+unit (Solo A i) ≤ pop A i v := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨Q,m,t⟩ := Woodswallow.from_column r.even i v
    apply Nat.le_trans _ m
    apply Nat.le_trans _ (Firefinch.limit Q [(i,none)])
    apply one r
    intro w a
    obtain ⟨k,u,h⟩ := Cattleegret.witness _ _ _ a.2.2
    obtain rfl := List.mem_singleton.mp u
    exact t _ h

end Ternary.Campion
