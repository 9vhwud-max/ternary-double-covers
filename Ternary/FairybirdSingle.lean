import Ternary.FairybirdRent

/-! Count only singleton sides among all deleting boxes at each selected axis. -/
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
theorem activity (i : Fin d) (A : List (Box d)) :
    Live (At (family id A) [(i,none)]) ↔ Solo A i := by
  rw [branch_at]
  constructor
  · rintro ⟨_,⟨⟨b,h,rfl⟩,_⟩,y⟩
    exact ⟨b,h,(Rosella.star _).mp y⟩
  exact fun h => present (Woodsnipe.pin h)

theorem singletons (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) :
    rent A M i+unit (Solo A i)≤mass id Q [(i,none)] := by
  rw [bill r s m q,←activity]
  exact Nat.add_le_add_left (local_bill (table r s (List.ne_nil_of_mem m) q)
    (add (Woodsnipe.empty s) m (by simp [Free]) none)) _

theorem sharpen (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) :
    2*Turaco.gap A M+3+unit (Solo A i)≤Q.length := by
  have := singletons r s m q
  have := rent_le A M i
  have := Firefinch.limit Q [(i,none)]
  omega

theorem varied (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) (y : k∈J) (e : i≠k)
    (v : Varies (At (family id A) [(i,none)]) k) :
    rent A M i+2≤mass id Q [(i,none)] := by
  have u := Woodsnipe.extra (table r s (List.ne_nil_of_mem m) q)
    (add (Woodsnipe.empty s) m (by simp [Free]) none) y (by simp [Free,e.symm])
  rw [yes v,yes (var_live v)] at u
  rw [bill r s m q]
  omega

end Ternary.Fairybird
