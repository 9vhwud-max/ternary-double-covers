import Ternary.StorkAfter

/-! Only require pressure at unmarked nonpoints. -/
namespace Ternary.Meadowlark
open Lower Chart
set_option maxHeartbeats 3590000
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
/-- The nonpoint test does not impose any lower bound at the
all-letter windows. Evenness is still imposed at all points. -/
structure StarLit (A : List (Box d)) : Prop where
  balanced : FlareCut.Balanced A
  serves : ∀ x, (∃ i, axis x i=none) → Active.count A x=0 → ∃ i, Pressure A i x

def StarFloor (r b : Nat) :=
  ∀ A : List (Box r), StarLit A → b ≤ A.length

theorem drop_points (h : Browncreeper.Lit A) : StarLit A :=
  ⟨h.balanced,fun x _ => h.serves x⟩

theorem section_even (h : StarLit A) (x : Window d) : (units A x).length%2=0 := by
  rw [Browncreeper.unitCount]
  exact Quartz.even h.balanced x

theorem degrees (h : StarLit A) (c : Window d) (hz : units A c = [])
    (i : Fin d) (hi : axis c i = none) (v : Fin 3) :
    (sliceEdges (edges A c i) i v).length % 2 = 0 := by
  rw [← child_edges A c hz i hi v]
  exact section_even h _

theorem letters (h : StarLit L) (j : Fin (d+1)) (v : Fin 3) :
    StarLit (restrictList L j v) := by
  refine ⟨take_even h.balanced j (some v),?_⟩
  rintro x ⟨i,e⟩ z
  obtain ⟨k,p⟩ := h.serves (extendAt x j (some v))
    ⟨old j i,by rw [old_window,e]⟩ (by rw [count_cut];exact z)
  have n : k≠j := by
    intro eq
    have r := p.1
    rw [eq,at_new] at r
    contradiction
  obtain ⟨t,rfl⟩ := old_onto j k n
  exact ⟨t,Wheatears.restrict_pressure p⟩

theorem locate (x : Window d) (h : stars x ≠ 0) : ∃ i, axis x i = none := by
  induction d with
  | zero => exact False.elim (h rfl)
  | succ d ih =>
    by_cases e : x.1=none
    · exact ⟨0,e⟩
    rw [Chart.stars,ite_eq_right e] at h
    obtain ⟨i,r⟩ := ih x.2 h
    exact ⟨i.succ,r⟩

theorem odd (h : StarLit A) (c : Window d) (hs : stars c ≠ 0) (hz : units A c = []) :
    ∃ i : Fin d, axis c i=none ∧ (edges A c i).length%2=1 := by
  obtain ⟨i,p⟩ := h.serves c (locate c hs) (Browncreeper.empty_test.mpr hz)
  exact ⟨i,p.1,(Browncreeper.edge_test p.2.1 p.1).mp p⟩

end Ternary.Meadowlark
