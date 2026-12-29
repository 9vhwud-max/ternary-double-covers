import Ternary.WoodswallowColumns

/-! Two arbitrary masks covering the pressured stars suffice for the simultaneous induction step. -/
namespace Ternary.Woodswallow
open Lower Chart
set_option maxHeartbeats 3030000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper Fernbird
variable {j : Fin (d+1)} {u : Cut} {k : Nat}
theorem cost (s : Weka.Below L) (p : FlareCut.Balanced L) {e : Nat}
    (h : CheckAt L U e) (m : Patch L j k) :
    Enough (singles L j) (singles U j) k := by
  obtain ⟨Q,b,f⟩ := glue p h m
  have y := (Weka.star s j).plain _ 0 (by decide) (fills_zero f)
  unfold Enough at y ⊢
  rw [List.length_append] at y
  omega

theorem light (s : Weka.Below L) (p : FlareCut.Balanced L)
    (m : Solo L j) (a : Patch L j 2) : Weka.Result L := by
  apply Monal.finish s p
  intro U h
  have z := cost s p h a
  obtain ⟨b,c,v,t⟩ := m
  have := List.length_pos_of_mem (free_mem c t)
  refine ⟨j,⟨b,c,v,t⟩,?_⟩
  unfold Enough live at z
  split at z <;> omega

end Ternary.Woodswallow
