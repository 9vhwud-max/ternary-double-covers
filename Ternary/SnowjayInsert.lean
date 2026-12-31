import Ternary.SnowjayRead

/-! A single labeled occurrence has cost one. -/
namespace Ternary.Snowjay
open Cycle Lift
set_option maxHeartbeats 7150000
set_option maxRecDepth 7156

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay
open Sandjay
open Kitejay
open Sunjay
open Waterjay (coord)

noncomputable def entry (b : Box d) (u : Slot) : Ledger d :=
  fun t x => if t=u then dotAt (form b) x else 0

theorem single (u : Slot) (n : Nat) :
    five (fun t => if t=u then n else 0)=n := by
  rcases slots u with rfl|rfl|rfl|rfl|rfl <;> simp [five]

theorem token (b : Box d) (u : Slot) : cost (entry b u)=1 := by
  have p : (fun t => area (entry b u t))=fun t => if t=u then 1 else 0 := by
    funext t
    by_cases k : t=u
    · subst t
      rw [ite_eq_left rfl]
      have e : entry b u u=dotAt (form b) := by funext x; simp [entry]
      rw [e,beam]
    rw [ite_eq_right k]
    have z : entry b u t=fun _ => 0 := by
      funext x
      simp [entry,k]
    rw [z,Marshjay.const,Nat.mul_zero]
  rw [cost,p,single]

theorem counted (W : Labels d) (b : Box d) (u : Slot) (m : W u=word b) (x : Colors d) :
    five (fun t => entry b u t (observe (W t) x))=hit b (input x) := by
  have e : (fun t => entry b u t (observe (W t) x)) =
      fun t => if t=u then hit b (input x) else 0 := by
    funext t
    by_cases v : t=u
    · subst t
      simp [entry,m,works]
    simp [entry,v]
  rw [e,single]

end Ternary.Snowjay
