import Ternary.WoodsnipeCost

/-! One mixed and two other tricoloured axes already force four units of root excess. -/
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
theorem trio (r : Critical A M) (i : Fin d) :
    Rosella.Three (At (family id A) []) i := by
  intro v
  obtain ⟨b,m,t⟩ := Campion.colour r i v
  exact ⟨_,⟨⟨b,m,rfl⟩,by simp [Rosella.Test]⟩,t⟩

theorem pin (b : Solo A i) : Pin (At (family id A) []) i := by
  obtain ⟨x,h,t⟩ := b
  exact ⟨_,⟨⟨x,h,rfl⟩,by simp [Rosella.Test]⟩,t⟩

theorem each (r : Critical A M) (b : Solo A i) (u : Cut) :
    Live (Branch (At (family id A) []) i u) := by
  cases u with
  | none => exact present (pin b)
  | some u => exact tri_marks (trio r i) u

theorem widen (p : Table A N J) (r : Critical A M) (b : Solo A i)
    (m : i∈J) (y : k∈J) (e : i≠k) (u : Cut) :
    1+Rosella.flag (At (family id A) []) i k u≤cost A N [(i,u)] := by
  have t := extra p (add (empty p.simple) m (by simp [Free]) u) y (by simp [Free,e.symm])
  rw [branch_at,yes (each r b u)] at t
  exact t

theorem three (p : Table A N J) (r : Critical A M) (b : Solo A i)
    (m : i∈J) (y : k∈J) (z : l∈J) (e : i≠k) (a : i≠l) (w : k≠l) :
    4≤cost A N [] := by
  have v (u : Cut) := two p (add (empty p.simple) m (by simp [Free]) u)
    y (by simp [Free,e.symm]) z (by simp [Free,a.symm]) w
  simp only [branch_at] at v
  have t := Ochrewing.triple (trio r i) (pin b) (trio r k) (trio r l)
    (widen p r b m y e) (widen p r b m z a) v
  rw [splits p (empty p.simple) m (by simp [Free])] at t
  omega

end Ternary.Woodsnipe
