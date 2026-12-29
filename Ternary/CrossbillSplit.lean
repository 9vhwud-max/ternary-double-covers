import Ternary.GreataukAxis

/-! The activity-adjusted budget grows at least twice over the four children. -/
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
noncomputable def price (A M : List (Box d)) (X : Path (Fin d)) :=
  mass id A X+mass id M X

noncomputable def flag (A : List (Box d)) (X : Path (Fin d)) :=
  unit (0<mass id A X)

noncomputable def due (A : List (Box d)) (X : Path (Fin d)) :=
  2^(d-X.length)+flag A X

def Warm (A M : List (Box d)) (X : Path (Fin d)) :=
  price A M X+2≤due A X

theorem active_iff : 0<mass id A X ↔ Live (At (family id A) X) := by
  refine ⟨?_,Cisticola.visible⟩
  intro h
  induction A with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons b A ih =>
    by_cases m : Rosella.Test X (read id b)
    · exact ⟨_,⟨b,List.mem_cons_self,rfl⟩,m⟩
    have y : 0<mass id A X := by
      unfold Cisticola.mass at *
      rw [total_cons,no m,Nat.zero_add] at h
      exact h
    obtain ⟨v,⟨c,k,t⟩,u⟩ := ih y
    exact ⟨v,⟨c,List.mem_cons_of_mem _ k,t⟩,u⟩

theorem spread (A : List (Box d)) (X : Path (Fin d)) (i : Fin d) :
    2*flag A X ≤ Greylag.four (fun u => flag A ((i,u)::X)) := by
  simp only [flag,active_iff,branch_at]
  exact span_credit _ i

theorem split (A M : List (Box d)) (X : Path (Fin d)) (i : Fin d) :
    Greylag.four (fun u => price A M ((i,u)::X))=2*price A M X := by
  unfold price
  rw [four_add,mass_sum,mass_sum,Nat.mul_add]

theorem due_split (s : Valid X) (b : Free X i) (A : List (Box d)) :
    2*due A X≤Greylag.four (fun u => due A ((i,u)::X)) := by
  have y := length_le (valid_more s b none)
  rw [List.length_cons] at y
  have m := spread A X i
  unfold due
  rw [binary (show X.length<d by omega)]
  simp only [Greylag.four,List.length_cons] at *
  omega

end Ternary.Crossbill
