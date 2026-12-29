import Ternary.SunbitternMore

/-! The unmarked pressure graph has no closed mixed triple. -/
namespace Ternary.Puffleg
open Lower Chart
set_option maxHeartbeats 3360000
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
variable {R : Fin d → Prop}
/-- If there is no fourth vertex, the star-only descent cannot take a second step. -/
theorem targets (r : Bullfinch.Stress A M) (c : Monkbird.Closed A M R)
    (y : R i) (b : Solo A i) (e : i≠k) (f : i≠l) (g : k≠l)
    (m : ∀ v, R v → v=i ∨ v=k ∨ v=l) : Monkbird.Arrow A M i k ∧ Monkbird.Arrow A M i l := by
  obtain ⟨X,_,_,a,w,j,t,diff,u,z,⟨o,bj⟩,⟨p,bt⟩⟩ := exit_set r c y b
  have sj : j≠i := fun v => o (List.mem_map.mpr ⟨_,w,v.symm⟩)
  have st : t≠i := fun v => p (List.mem_map.mpr ⟨_,w,v.symm⟩)
  have h : (j=k ∧ t=l) ∨ (j=l ∧ t=k) := by
    rcases (m j u).resolve_left sj with q|q <;>
      rcases (m t z).resolve_left st with v|v <;> grind
  have both (x : Fin d) (n : (x,none)∈X) : x=i := by
    have xj : x≠j := fun v => o (List.mem_map.mpr ⟨_,n,v⟩)
    have xt : x≠t := fun v => p (List.mem_map.mpr ⟨_,n,v⟩)
    have v := m x (a _ n).1
    grind
  obtain ⟨j',q,v⟩ := bj
  obtain ⟨t',s,b⟩ := bt
  rw [both _ q] at v
  rw [both _ s] at b
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨v,b⟩
  exact ⟨b,v⟩

theorem fourth (r : Bullfinch.Stress A M) (c : Monkbird.Closed A M R)
    (y : R i) (b : Solo A i) (u : R k) (z : R l) (e : i≠k) (f : i≠l) (g : k≠l) :
    ∃ v, R v ∧ v≠i ∧ v≠k ∧ v≠l := by
  apply Classical.byContradiction
  intro h
  have m (v) (t : R v) : v=i ∨ v=k ∨ v=l := by
    by_cases a : v=i
    · exact .inl a
    by_cases s : v=k
    · exact .inr (.inl s)
    exact .inr (.inr (Classical.byContradiction (fun q => h ⟨v,t,a,s,q⟩)))
  obtain ⟨a,t⟩ := targets r c y b e f g m
  have d := targets r c u (mixed r.even a) e.symm g f
    (fun v w => by have := m v w;grind)
  have n := targets r c z (mixed r.even t) f.symm g.symm e
    (fun v w => by have := m v w;grind)
  obtain ⟨v,x,q,k',w⟩ := Sunbittern.more r b d.1 n.1 g
  refine h ⟨v,?_,x,q,k'⟩
  rcases w with j|j|j
  · exact c _ y _ j
  · exact c _ u _ j
  exact c _ z _ j

end Ternary.Puffleg
