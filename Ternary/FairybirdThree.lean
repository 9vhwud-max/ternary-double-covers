import Ternary.FairybirdArrows

/-! Use a shared singleton with a third incoming arrow for one further unit. -/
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
variable {t : Fin d}
theorem local_four (p : Table A N J) (x : Part J X)
    (a : Rosella.Three (At (family id A) X) k) (b : Pin (At (family id A) X) k)
    (c : Rosella.Three (At (family id A) X) l)
    (h : Rosella.Three (At (family id A) X) t)
    (m : k∈J) (y : l∈J) (z : t∈J)
    (mk : Free X k) (ml : Free X l) (mt : Free X t)
    (e : k≠l) (f : k≠t) (g : l≠t) : 4≤cost A N X := by
  have o (u : Cut) : Live (Branch (At (family id A) X) k u) := by
    cases u with
    | none => exact present b
    | some v => exact tri_marks a v
  have r {i : Fin d} (j : i∈J) (w : Free X i) (v : k≠i) (u : Cut) :
      1+Rosella.flag (At (family id A) X) k i u≤cost A N ((k,u)::X) := by
    have l := Woodsnipe.extra p (add x m mk u) j (free_more w v.symm u)
    rw [branch_at,yes (o u)] at l
    exact l
  have u (v : Cut) := Woodsnipe.two p (add x m mk v) y (free_more ml e.symm v)
    z (free_more mt f.symm v) g
  simp only [branch_at] at u
  have w := Ochrewing.triple a b c h (r y ml e) (r z mt f) u
  rw [splits p x m mk] at w
  omega

theorem three_arrows (r : Critical A M) (s : J.Nodup) (m : i∈J)
    (q : Shields A M Q J) (a : k∈J) (b : l∈J) (c : t∈J)
    (u : Weka.Spoke A k i) (v : Weka.Spoke A l i) (w : Weka.Spoke A t i)
    (h : Pin (At (family id A) [(i,none)]) k)
    (e : k≠l) (f : k≠t) (g : l≠t) :
    rent A M i+4≤mass id Q [(i,none)] := by
  rw [bill r s m q]
  exact Nat.add_le_add_left (local_four (table r s (List.ne_nil_of_mem m) q)
    (add (Woodsnipe.empty s) m (by simp [Free]) none)
    (incoming r.even u) h (incoming r.even v) (incoming r.even w)
    a b c (by simp [Free,u.1.symm]) (by simp [Free,v.1.symm])
    (by simp [Free,w.1.symm]) e f g) _

end Ternary.Fairybird
