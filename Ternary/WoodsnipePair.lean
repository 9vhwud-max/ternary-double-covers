import Ternary.WoodsnipeTriple

/-! In the two-axis case at least ten active cells and the entire deleting list must be funded. -/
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
theorem pair_row (r : Critical A M) (e : k≠i) (q : Shields A M Q [k,i])
    (u : Cut) : span (Branch (At (family id A) []) i u) k+Turaco.credit Q [(i,u)]
      ≤2*cost A (M++Q) [(i,u)] := by
  have p := table r (J:=[k,i]) (by simp [e]) (by simp) q
  have b := add (empty p.simple) (i:=i) (by simp) (by simp [Free]) u
  have a (v : Cut) : scan (At (family id A) [(i,u)]) k v+
      Turaco.credit Q [(k,v),(i,u)]≤cost A (M++Q) [(k,v),(i,u)] := by
    have t := Turaco.leaf r (X:=[(k,v),(i,u)]) (by simp [Valid,e]) (by simp) q
    unfold Crossbill.due Crossbill.flag at t
    rw [Crossbill.active_iff,branch_at] at t
    unfold cost scan
    omega
  have t := four_mono a
  rw [four_add,splits p b (i:=k) (by simp) (by simp [Free,e]),branch_at] at t
  exact Nat.le_trans (Nat.add_le_add_left (salvage Q [(i,u)] k) _) t

theorem branch_cost (r : Critical A M) (b : Solo A i) (e : k≠i)
    (q : Shields A M Q [k,i]) (u : Cut) :
    2+Rosella.flag (At (family id A) []) i k u+Turaco.credit Q [(i,u)]
      ≤2*cost A (M++Q) [(i,u)] := by
  apply Nat.le_trans _ (pair_row r e q u)
  apply Nat.add_le_add_right
  unfold Rosella.flag
  by_cases h : Varies (Branch (At (family id A) []) i u) k
  · rw [yes h];exact Rosella.spread h
  rw [Rosella.no h]
  exact Rosella.two (each r b u) _

theorem pair (r : Critical A M) (b : Solo A i) (e : k≠i)
    (q : Shields A M Q [k,i]) :
    10+Q.length≤4*cost A (M++Q) [] := by
  have p := table r (J:=[k,i]) (by simp [e]) (by simp) q
  have t := four_mono (branch_cost r b e q)
  rw [four_add,four_add,four_mul,splits p (empty p.simple) (i:=i) (by simp) (by simp [Free])] at t
  have y := salvage Q [] i
  have n : ¬Trogon.Starred ([] : Path (Fin d)) := by simp [Trogon.Starred]
  rw [Turaco.credit,ite_eq_right n,mass_empty] at y
  have z := tri_diffs (trio r i) (trio r k)
  unfold diffsum at z
  have l : Greylag.four (fun _ => 2)=8 := rfl
  omega

end Ternary.Woodsnipe
