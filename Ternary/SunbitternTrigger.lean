import Ternary.SunbitternRow

/-! Two tricoloured free axes at a hot path force another actual crossing after both cuts. -/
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
theorem triggered (s : Valid X) (f : Free X i) (g : Free X k) (e : i≠k)
    (a : Rosella.Three (At (family id A) X) i)
    (b : Rosella.Three (At (family id A) X) k) (h : Hot A M X) :
    ∃ u v, Warm A M ((k,v)::(i,u)::X) := by
  apply Classical.byContradiction
  intro n
  have t := four_mono (fun u => entry s f g e (M:=M) u (fun v m => n ⟨u,v,m⟩))
  rw [four_add,four_add,four_add,Crossbill.split] at t
  let B := At (family id A) X
  change Greylag.four (fun _ => 2^(d-(X.length+1)))+span B i+diffsum B i k≤_ at t
  have y := tri_span a
  have m := tri_diffs a b
  have l := length_le (valid_more s f none)
  rw [List.length_cons] at l
  have z : Crossbill.price A M X+3≤2^(d-X.length)+unit (0<mass id A X) := h
  rw [binary (show X.length<d by omega)] at z
  have w : unit (0<mass id A X)≤1 := by unfold unit;split <;> decide
  simp only [Greylag.four] at t
  dsimp only [B] at t
  omega

theorem outlet (r : Bullfinch.Stress A M) (s : Valid X) (f : Free X i)
    (g : Free X k) (e : i≠k) (a : Rosella.Three (At (family id A) X) i)
    (b : Rosella.Three (At (family id A) X) k) (h : Hot A M X) :
    ∃ u v w, Trouble A M ((k,v)::(i,u)::X) w := by
  obtain ⟨u,v,z⟩ := triggered s f g e a b h
  exact ⟨u,v,Monkbird.loss r (valid_more (valid_more s f _) (free_more g e.symm u) _)
    (by simp) z⟩

end Ternary.Sunbittern
