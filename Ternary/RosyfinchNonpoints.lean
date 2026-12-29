import Ternary.TreepipitNumbers

/-! Localise exceptions to unmarked windows that actually star a chosen column. -/
namespace Ternary.Rosyfinch
open Lower Chart
set_option maxHeartbeats 3620000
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
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
/-- List just the unserved rows having a star in the named set.
Rows already erased by the products in D need not be listed. -/
def Leaks (A D : List (Box d)) (J : List (Fin d)) (W : List (Window d)) :=
  ∀ x, Active.count A x=0 → Active.count D x=0 →
    (∃ j ∈ J, axis x j=none) → (∀ i∈J, ¬Pressure A i x) → x∈W

theorem entire (m : J.length=d) (n : J.Nodup) (i : Fin d) : i∈J := by
  apply Classical.byContradiction
  intro z
  have t : (i::J).Nodup := List.nodup_cons.mpr ⟨z,n⟩
  have l := t.length_le_of_subset (show i::J ⊆ List.finRange d by intro j _;simp)
  rw [List.length_cons,List.length_finRange] at l
  omega

theorem complete (h : FlareCut.Balanced A) (m : J.length=d) (n : J.Nodup)
    (y : Leaks A D J W) (t : ∀ x ∈ W, 0<Active.count Q x) :
    StarLit (A++(D++Q)++(D++Q)) := by
  let U := D++Q
  constructor
  · intro a
    have p := h a
    simp only [tally,List.map_append,List.sum_append] at p ⊢
    omega
  rintro x ⟨j,s⟩ z
  have e : Active.count (A++U++U) x=Active.count A x+Active.count D x+Active.count Q x+
      Active.count D x+Active.count Q x := by
    simp [U,Active.count,total,List.map_append,List.sum_append,Nat.add_assoc]
  change Active.count (A++U++U) x=0 at z
  obtain ⟨i,_,p⟩ : ∃ i∈J, Pressure A i x := by
    apply Classical.byContradiction
    intro r
    have := t x (y x (by omega) (by omega) ⟨j,entire m n j,s⟩
      (fun i l w => r ⟨i,l,w⟩))
    omega
  refine ⟨i,(edge_test z p.1).mpr ?_⟩
  have o := (edge_test p.2.1 p.1).mp p
  simp only [edges,List.filter_append,List.length_append] at o ⊢
  omega

theorem base_prices (f : StarFloor d b) (p : FlareCut.Balanced A)
    (m : J.length=d) (n : J.Nodup) (t : Leaks A D J W) :
    b≤A.length+2*D.length+2*W.length ∧ b≤A.length+2*D.length+W.length+1 := by
  obtain ⟨_,h,l,z⟩ := pay_rows W
  have r := f _ (complete p m n t z)
  simp only [List.length_append] at r
  omega

end Ternary.Rosyfinch
