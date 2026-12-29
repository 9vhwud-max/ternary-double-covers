import Ternary.CampionDelete

/-! A single trace preserves every pressure subset count and any chosen deletion pattern. -/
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
/-- Pull any chosen box deletions down the ordinary trace, uniformly
for all sums of pressure columns. -/
theorem pull (t : Tinamous.Trace D A g) (Q : List (Box d)) :
    ∃ B : List (Box o), B.length≤Q.length ∧
      ∀ w : Window o, ∃ x : Window d,
        Active.count A x=Active.count D w ∧ Active.count Q x=Active.count B w ∧
        ∀ K, hits A (K.map g) x=hits D K w := by
  induction t with
  | same => exact ⟨Q,Nat.le_refl _,fun w => ⟨w,rfl,rfl,fun K => by simp⟩⟩
  | @cut d L f j u t ih =>
    obtain ⟨B,s,a⟩ := ih (takeCut Q j u)
    refine ⟨B,Nat.le_trans s (Woodswallow.cut_length _ _ _),?_⟩
    intro w
    obtain ⟨x,z,y,b⟩ := a w
    refine ⟨extendAt x j u,by rw [count_cut,z],by rw [count_cut,y],?_⟩
    intro K
    have h := Wheatears.project x (K.map f) L j u
    rw [List.map_map,b] at h
    exact h

theorem transfer (t : Tinamous.Trace D A g) (Q : List (Box d)) :
    ∃ B : List (Box o), B.length≤Q.length ∧
      ∀ K, Shields A [] Q (K.map g) → Shields D P B K := by
  obtain ⟨B,s,a⟩ := pull t Q
  refine ⟨B,s,?_⟩
  intro K v w h
  obtain ⟨x,z,y,b⟩ := a w
  rw [←y]
  exact v x ⟨z.trans h.1,rfl,by rw [b];exact h.2.2⟩

theorem hit (t : Tinamous.Trace D A g) (r : Critical D P)
    (s : K.Nodup) (b : K≠[]) (h : Q.length≤Turaco.gap D P+1) :
    ∃ x, Odd A [] (K.map g) x ∧ Active.count Q x=0 := by
  obtain ⟨B,u,c⟩ := pull t Q
  obtain ⟨w,a,e⟩ := Turaco.robust r s b (Nat.le_trans u h)
  obtain ⟨x,z,y,l⟩ := c w
  exact ⟨x,⟨z.trans a.1,rfl,by rw [l];exact a.2.2⟩,y.trans e⟩

theorem mixed_hit (t : Tinamous.Trace D A g) (r : Critical D P)
    (s : K.Nodup) {i : Fin o} (m : i∈K) (v : Solo D i) (h : Q.length≤Turaco.gap D P+2) :
    ∃ x, Odd A [] (K.map g) x ∧ Active.count Q x=0 := by
  obtain ⟨B,u,c⟩ := pull t Q
  obtain ⟨w,a,e⟩ := Campion.deletion r s m v (Nat.le_trans u h)
  obtain ⟨x,z,y,l⟩ := c w
  exact ⟨x,⟨z.trans a.1,rfl,by rw [l];exact a.2.2⟩,y.trans e⟩

end Ternary.Hatchetwing
