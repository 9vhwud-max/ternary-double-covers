import Ternary.BrowncreeperTest

/-! Even lists lighting the empty rows, and their three letter sections. -/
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
/-- The pressure test only requires a witness on unmarked rows.
There is no prescribed residue on marked rows beyond evenness. -/
structure Lit (A : List (Box d)) : Prop where
  balanced : FlareCut.Balanced A
  serves : ∀ x, Active.count A x=0 → ∃ i, Pressure A i x

theorem of_double (h : Double A) : Lit A := by
  refine ⟨fun t => by rw [h t],?_⟩
  intro x z
  obtain ⟨i,hi,ho⟩ := Chart.odd_dir h x (empty_test.mp z)
  exact ⟨i,(edge_test z hi).mpr ho⟩

theorem even_units (h : Lit A) (x : Window d) : (units A x).length%2=0 := by
  rw [unitCount]
  exact Quartz.even h.balanced x

theorem odd_dir (h : Lit A) (x : Window d) (hz : units A x=[]) :
    ∃ i : Fin d, axis x i=none ∧ (edges A x i).length%2=1 := by
  obtain ⟨i,p⟩ := h.serves x (empty_test.mpr hz)
  exact ⟨i,p.1,(edge_test p.2.1 p.1).mp p⟩

theorem even_degrees (h : Lit A) (c : Window d) (hz : units A c = [])
    (i : Fin d) (hi : axis c i = none) (v : Fin 3) : (sliceEdges (edges A c i) i v).length % 2 = 0 := by
  rw [← child_edges A c hz i hi v]
  exact Browncreeper.even_units h _

theorem fixed (h : Lit L) (j : Fin (d+1)) (v : Fin 3) :
    Lit (restrictList L j v) := by
  refine ⟨take_even h.balanced j (some v),?_⟩
  intro x z
  obtain ⟨k,p⟩ := h.serves (extendAt x j (some v)) (by rw [count_cut];exact z)
  have n : k≠j := by
    intro e
    have r := p.1
    rw [e,at_new] at r
    contradiction
  obtain ⟨i,rfl⟩ := old_onto j k n
  exact ⟨i,Wheatears.restrict_pressure p⟩

end Ternary.Browncreeper
