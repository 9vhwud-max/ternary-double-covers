import Ternary.HornedowlBase

/-! An exceptional row survives in just one child, unlike a deleting box. -/
namespace Ternary.Hornedowl
open Lower Chart
set_option maxHeartbeats 3530000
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
noncomputable def rows (Y : List (Window (d+1))) (j : Fin (d+1)) (u : Cut) :=
  (Y.filter fun x => decide (axis x j=u)).map (rest j)

theorem localize (h : Blocked L V (J.map (old j)) Y) (u : Cut) :
    Blocked (takeCut L j u) (takeCut V j u) J (rows Y j u) := by
  intro x z y b
  have a := h (extendAt x j u) (by rw [count_cut];exact z) (by rw [count_cut];exact y)
  refine List.mem_map.mpr ⟨extendAt x j u,List.mem_filter.mpr ⟨a ?_,by simp [at_new]⟩,cancel x⟩
  intro k m p
  obtain ⟨i,c,rfl⟩ := List.mem_map.mp m
  exact b i c (Wheatears.restrict_pressure p)

theorem rows_sum (Y : List (Window (d+1))) (j : Fin (d+1)) :
    Greylag.four (fun u => (rows Y j u).length)=Y.length := by
  simp only [Greylag.four,rows,List.length_map]
  induction Y with
  | nil => rfl
  | cons w Y ih =>
    have c : ∀ t : Cut, t=some 0 ∨ t=some 1 ∨ t=some 2 ∨ t=none := by
      intro t;cases t <;> decide +revert
    rcases c (axis w j) with a|a|a|a <;>
      simp [a] <;> omega

end Ternary.Hornedowl
