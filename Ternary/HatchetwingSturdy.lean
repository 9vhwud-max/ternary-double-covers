import Ternary.HatchetwingLift

/-! Uniform pressure independence on the original axes of the filled critical descendant. -/
namespace Ternary.Hatchetwing
open Lower Chart
set_option maxHeartbeats 3400000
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
/-- The erasure property concerns the actual original pressure matrix. -/
def Sturdy (A : List (Box d)) (f : Fin n → Fin d) (k : Nat) :=
  ∀ Q : List (Box d), Q.length≤k →
    ∀ J : List (Fin n), J.Nodup → J≠[] →
      ∃ x, Odd A [] (J.map f) x ∧ Active.count Q x=0

theorem all_axes (t : Tinamous.Trace D A g) (r : Critical D P) :
    Sturdy A g (Turaco.gap D P+1) := by
  intro Q h K a b
  exact hit t r a b h

theorem active_axes (t : Tinamous.Trace D A g) (r : Critical D P)
    {f : Fin n → Fin o} (b : ∀ i j, f i=f j → i=j) (v : ∀ i, Solo D (f i)) :
    Sturdy A (g ∘ f) (Turaco.gap D P+2) := by
  intro Q h J a c
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil J c
  have s := (injective_map f b _).mpr a
  have y := mixed_hit t r s (List.mem_map.mpr ⟨i,m,rfl⟩) (v i) h
  simpa only [List.map_map] using y

theorem core (t : Tinamous.Trace D A g) {i : Fin o} (s : Woodswallow.Core D 3 i) :
    Woodswallow.Core A 3 (g i) := by
  induction t with
  | same => exact s
  | cut _ _ _ ih => exact Woodswallow.inherit_core ih

end Ternary.Hatchetwing
