import Ternary.PufflegTriple

/-! Every nonempty closed mixed set contains at least four distinct vertices. -/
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
theorem four_vertices (r : Bullfinch.Stress A M) (c : Monkbird.Closed A M R)
    (y : R i) (b : Solo A i) :
    ∃ j k l, R j ∧ R k ∧ R l ∧ i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l := by
  obtain ⟨X,_,_,_,w,j,k,g,u,z,o,p⟩ := exit_set r c y b
  have sj : i≠j := fun v => o.1 (List.mem_map.mpr ⟨_,w,v⟩)
  have sk : i≠k := fun v => p.1 (List.mem_map.mpr ⟨_,w,v⟩)
  obtain ⟨l,v,a,m,n⟩ := fourth r c y b u z sj sk g
  exact ⟨j,k,l,u,z,v,sj,sk,a.symm,g,m.symm,n.symm⟩

theorem width (r : Bullfinch.Stress A M) {n : Nat} {f : Fin n → Fin d}
    (p : 0<n) (c : ∀ i k, Monkbird.Arrow A M (f i) k → ∃ j, f j=k)
    (b : ∀ i, Solo A (f i)) : 4≤n := by
  let i : Fin n := ⟨0,p⟩
  let T (x : Fin d) := ∃ j, f j=x
  have v : Monkbird.Closed A M T := by
    rintro _ ⟨k,rfl⟩ l h
    exact c k l h
  obtain ⟨_,_,_,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩,a,m,e,t,y,u⟩ :=
    four_vertices r v ⟨i,rfl⟩ (b i)
  have h : ([i,j,k,l] : List (Fin n)).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil]
    grind
  have := Songlark.width h
  exact this

end Ternary.Puffleg
