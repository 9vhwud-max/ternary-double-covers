import Ternary.MonkbirdExit

/-! A varying direction pays an additional unit even at a one-unit activation price. -/
namespace Ternary.Sunbittern
open Lower Chart
set_option maxHeartbeats 3350000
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
open Monkbird
variable {k l : Fin d}
/-- Costs are not shifted; one unit at an active grandchild is enough. -/
theorem row (s : Valid X) (f : Free X i) (v : ∀ u, ¬Warm A M ((i,u)::X)) :
    2^(d-X.length)+unit (Live (At (family id A) X))+
       unit (Varies (At (family id A) X) i) ≤ Crossbill.price A M X+2 := by
  let B := At (family id A) X
  have e (u : Cut) : 2^(d-(X.length+1))+scan B i u ≤
      Crossbill.price A M ((i,u)::X)+1 := by
    have y := v u
    unfold Warm Crossbill.due Crossbill.flag at y
    rw [List.length_cons,active_iff,branch_at] at y
    apply Nat.le_of_lt_succ
    exact Nat.lt_of_not_le y
  have t := four_mono e
  rw [four_add,four_add,Crossbill.split] at t
  change Greylag.four (fun _ => 2^(d-(X.length+1))) + span B i ≤ _ at t
  have a := length_le (valid_more s f none)
  rw [List.length_cons] at a
  rw [binary (by omega : X.length<d)]
  simp only [Greylag.four] at t
  change _+unit (Live B)+unit (Varies B i)≤_
  by_cases q : Varies B i
  · have := Rosella.spread q
    rw [yes q,yes (var_live q)]
    omega
  rw [no q]
  by_cases h : Live B
  · have := Rosella.two h i
    rw [yes h];omega
  rw [no h];omega

theorem entry (s : Valid X) (f : Free X i) (g : Free X k) (e : i≠k)
    (u : Cut) (v : ∀ a, ¬Warm A M ((k,a)::(i,u)::X)) :
    2^(d-(X.length+1))+scan (At (family id A) X) i u +
       Rosella.flag (At (family id A) X) i k u ≤ Crossbill.price A M ((i,u)::X)+2 := by
  have z := row (valid_more s f u) (free_more g e.symm u) v
  rw [List.length_cons,branch_at] at z
  exact z

end Ternary.Sunbittern
