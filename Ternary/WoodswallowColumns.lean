import Ternary.WoodswallowPatch

/-! Every pair column patches all pressure windows, but other patches are also admissible. -/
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
theorem from_column (p : FlareCut.Balanced L) (j : Fin (d+1)) (v : Fin 3) :
    Patch L j (pop L j v) := by
  let B := column L j v
  refine ⟨B.map (fun b => extendAt b j (Side.one 0)),?_,?_⟩
  · rw [List.length_map]
    unfold B column
    rw [LimeFree.hueSize,pop_hue];exact Nat.le_refl _
  intro x r
  obtain ⟨y,a⟩ := peel x j
  rw [r.1] at a
  subst x
  obtain ⟨e,t⟩ := (Weka.exact_test p y j).mp r
  have z := common p e v
  change 0<Active.count _ (KiteFace.star j y)
  rw [NovaCover.freeCount,pad]
  unfold B;omega

theorem larger {i : Fin d} {n : Nat} (a : Patch A i n) (h : n≤k) : Patch A i k := by
  obtain ⟨Q,m,v⟩ := a
  exact ⟨Q,Nat.le_trans m h,v⟩

theorem multiplicity (p : FlareCut.Balanced A) {i : Fin d} (a : Core A k i) (v : Fin 3) :
    k<pop A i v := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => exact Nat.lt_of_not_ge fun z => a.2 (larger (from_column p i v) z)

theorem rich (p : FlareCut.Balanced A) {i : Fin d} (a : Core A 3 i) :
    Rich A i := ⟨a.1,fun v => multiplicity p a v⟩

theorem glue (p : FlareCut.Balanced L) {e : Nat} (h : CheckAt L U e)
    (m : Patch L j k) :
    ∃ Q : List (Box d), Q.length≤k ∧ Fills (singles L j) (singles U j ++ Q) := by
  obtain ⟨V,b,t⟩ := m
  refine ⟨singles V j,Nat.le_trans (cut_length V j none) b,?_⟩
  intro x
  have a : Active.count (singles U j++singles V j) x=
      Active.count (singles U j) x+Active.count (singles V j) x := by simp [Active.count,total]
  rw [a]
  by_cases z : Paid (singles L j) (singles U j) x
  · unfold Paid at z;omega
  have y := t _ (Weka.lost p (each h j x) z)
  rw [count_cut] at y
  change 0<Active.count (singles V j) x at y
  omega

end Ternary.Woodswallow
