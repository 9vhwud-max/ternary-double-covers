import Ternary.WoodsnipeTable

/-! The exact integer splitting law and its second-coordinate variation bill. -/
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
theorem local_bill (p : Table A N J) (x : Part J X) :
    unit (Live (At (family id A) X))≤cost A N X := by
  have h := p.ok _ x
  unfold Crossbill.due Crossbill.flag at h
  rw [Crossbill.active_iff] at h
  unfold cost
  omega

theorem separate (p : Table A N J) (x : Part J X) :
    Crossbill.price A N X=2^(d-X.length)+cost A N X := by
  have h := p.ok _ x
  unfold Crossbill.due at h
  unfold cost
  omega

theorem splits (p : Table A N J) (x : Part J X) (m : i∈J) (f : Free X i) :
    Greylag.four (fun u => cost A N ((i,u)::X))=2*cost A N X := by
  have t := Crossbill.split A N X i
  have v := length_le (valid_more (valid x) f none)
  rw [List.length_cons] at v
  rw [separate p x,binary (show X.length<d by omega)] at t
  simp only [Greylag.four,separate p (add x m f _),List.length_cons] at t ⊢
  omega

theorem sum (p : Table A N J) (x : Part J X) (m : i∈J) (f : Free X i) :
    span (At (family id A) X) i≤2*cost A N X := by
  rw [←splits p x m f]
  apply four_mono
  intro u
  have t := local_bill p (add x m f u)
  rw [branch_at] at t
  exact t

theorem extra (p : Table A N J) (x : Part J X) (m : i∈J) (f : Free X i) :
    unit (Live (At (family id A) X))+unit (Varies (At (family id A) X) i)≤cost A N X := by
  have t := sum p x m f
  by_cases h : Varies (At (family id A) X) i
  · have := Rosella.spread h
    rw [yes h,yes (var_live h)]
    omega
  rw [Rosella.no h,Nat.add_zero]
  exact local_bill p x

theorem two (p : Table A N J) (x : Part J X) (m : i∈J) (f : Free X i)
    (y : k∈J) (g : Free X k) (e : i≠k) :
    span (At (family id A) X) i+diffsum (At (family id A) X) i k≤2*cost A N X := by
  have t := four_mono (fun u => extra p (add x m f u) y (free_more g e.symm u))
  rw [four_add,splits p x m f] at t
  simp only [branch_at] at t
  exact t

end Ternary.Woodsnipe
