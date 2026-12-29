import Ternary.FairybirdSingle

/-! One and two incoming pressure arrows sharpen the singleton charge. -/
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
theorem incoming (p : FlareCut.Balanced A) (h : Weka.Spoke A k i) :
    Rosella.Three (At (family id A) [(i,none)]) k := by
  have a := (Songlark.arrows id A k i).mpr (Weka.to_joint p h)
  rw [branch_at]
  intro v
  obtain ⟨b,t,e⟩ := a v
  obtain ⟨y,m⟩ := on_star.mp t
  exact ⟨b,⟨⟨y,by simp [Rosella.Test]⟩,(Rosella.star _).mpr m⟩,e⟩

theorem arrow (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) (y : k∈J) (h : Weka.Spoke A k i) :
    rent A M i+2≤mass id Q [(i,none)] :=
  varied r s m q y h.1 (tri_var (incoming r.even h))

theorem busy (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) (y : k∈J) (h : Weka.Spoke A k i)
    (z : l∈J) (e : l≠i) (v : k≠l)
    (g : Varies (At (family id A) [(i,none)]) l) :
    rent A M i+3≤mass id Q [(i,none)] := by
  have w := Woodsnipe.two (table r s (List.ne_nil_of_mem m) q)
    (add (Woodsnipe.empty s) m (by simp [Free]) none) y (by simp [Free,h.1.symm]) z
      (by simp [Free,e]) v
  have := Ochrewing.busy (incoming r.even h) g
  rw [bill r s m q]
  omega

theorem two_arrows (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) (y : k∈J) (h : Weka.Spoke A k i)
    (z : l∈J) (u : Weka.Spoke A l i) (v : k≠l) :
    rent A M i+3≤mass id Q [(i,none)] :=
  busy r s m q y h z u.1.symm v (tri_var (incoming r.even u))

end Ternary.Fairybird
