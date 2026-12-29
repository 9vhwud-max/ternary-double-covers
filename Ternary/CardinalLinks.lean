import Ternary.CardinalSource

/-! Find a strongly connected source component inside any source. -/
namespace Ternary.Cardinal
open Lower Chart
set_option maxHeartbeats 3640000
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
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
/-- A minimal nonempty predecessor-closed list is strongly connected. -/
theorem minimal (h : Source E J)
    (l : ∀ t, Source E t → t⊆J → J.length≤t.length) :
    Malkoha.Links (fun i j => E (J.get i) (J.get j)) := by
  rintro r ⟨i,y⟩ a k
  apply Classical.byContradiction
  intro b
  let p (x : Fin d) := decide (∃ j, ¬r j ∧ J.get j=x)
  let t := J.filter p
  have e (x) : x∈t ↔ x∈J ∧ ∃ j, ¬r j ∧ J.get j=x := by simp [t,p]
  have z : Source E t := by
    refine ⟨List.length_pos_of_mem ((e _).mpr ⟨J.get_mem k,k,b,rfl⟩),
      List.filter_sublist.nodup h.diff,?_⟩
    intro x m v g
    obtain ⟨u,j,f,rfl⟩ := (e x).mp m
    obtain ⟨w,rfl⟩ := List.mem_iff_get.mp (h.shut _ u v g)
    exact (e _).mpr ⟨J.get_mem w,w,fun q => f (a _ _ q g),rfl⟩
  have eq : t=J := List.filter_sublist.eq_of_length_le (l t z List.filter_sublist.subset)
  have m : J.get i∈t := by rw [eq];exact J.get_mem i
  obtain ⟨j,x,g⟩ := ((e _).mp m).2
  exact x (Malkoha.indices h.diff j i g ▸ y)

theorem component (h : Source E J) :
    ∃ K, Source E K ∧ K⊆J ∧ Malkoha.Links (fun i j => E (K.get i) (K.get j)) := by
  obtain ⟨K,g,u,l⟩ := shortest h
  exact ⟨K,g,u,minimal g l⟩

end Ternary.Cardinal
