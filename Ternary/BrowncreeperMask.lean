import Ternary.BrowncreeperLift

/-! Duplicate the deleting masks, then restrict outside the proposed transversal. -/
namespace Ternary.Browncreeper
open Lower Chart
set_option maxHeartbeats 3490000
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
open Weka
variable {i : Fin d} {x : Window d}
variable {J : List (Fin d)} {Q : List (Box d)}

/-- Hit all unmarked rows after deleting every row marked by Q. -/
def Meets (A Q : List (Box d)) (J : List (Fin d)) :=
  ∀ x, Active.count A x=0 → Active.count Q x=0 → ∃ i ∈ J, Pressure A i x

/-- A list served by a specified set of coordinates. -/
structure Served (A : List (Box d)) (J : List (Fin d)) : Prop where
  balanced : FlareCut.Balanced A
  covers : ∀ x, Active.count A x=0 → ∃ i ∈ J, Pressure A i x

theorem lit (h : Served A J) : Lit A :=
  ⟨h.balanced,fun x z => by obtain ⟨i,_,p⟩ := h.covers x z;exact ⟨i,p⟩⟩

theorem twice (p : FlareCut.Balanced A) (h : Meets A Q J) : Served (A++Q++Q) J := by
  constructor
  · intro t
    have e := p t
    simp only [tally,List.map_append,List.sum_append] at e ⊢
    omega
  intro x z
  have e : Active.count (A++Q++Q) x=Active.count A x+Active.count Q x+Active.count Q x := by
    simp only [Active.count,total,List.map_append,List.sum_append]
  obtain ⟨i,m,o⟩ := h x (by omega) (by omega)
  refine ⟨i,m,(edge_test z o.1).mpr ?_⟩
  have k := (edge_test o.2.1 o.1).mp o
  simp only [edges,List.filter_append,List.length_append] at k ⊢
  omega

theorem outside (h : Served L (J.map (old j))) (u : Cut) :
    Served (takeCut L j u) J := by
  refine ⟨take_even h.balanced j u,?_⟩
  intro x z
  obtain ⟨k,m,p⟩ := h.covers (extendAt x j u) (by rw [count_cut];exact z)
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp m
  exact ⟨i,a,Wheatears.restrict_pressure p⟩

end Ternary.Browncreeper
