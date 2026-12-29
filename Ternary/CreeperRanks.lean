import Ternary.CreeperStrict

/-! The same result for strongly connected sets or ranks of four in the usual rich three-colour graph. -/
namespace Ternary.Creeper
open Lower Chart
set_option maxHeartbeats 3050000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
open Littleauk

def Limit (A : List (Box d)) :=
  ∀ n, 0<n → ∀ f : Fin n → Fin d, (∀ i j, f i=f j → i=j) →
    (∀ i, Rich A (f i)) → Links (fun i j => Joint A (f i) (f j)) → n≤4

def RankedFour (A : List (Box d)) :=
  ∃ t : Fin d → Nat, (∀ i j, Rich A i → Rich A j → Joint A i j → t j≤t i) ∧
    ∀ z, Small (fun i => Rich A i ∧ t i=z)

theorem old_graph (p : FlareCut.Balanced A) (h : Limit A) : Width A (Core A 3) 4 := by
  intro n b g e r v
  refine h n b g e (fun i => Woodswallow.rich p (r i)) ?_
  intro R y a
  exact v R y fun i l x t => a _ _ x (Weka.to_joint p t)

theorem small_fin (v : Small (fun _ : Fin n => True)) : n≤4 := by
  by_cases h : n≤4
  · exact h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  let y : Fin n := ⟨4,by omega⟩
  have q : Quad i j k l := by constructor <;> simp [i,j,k,l]
  have r := v q trivial trivial trivial trivial y trivial
  simp [i,j,k,l,y] at r

theorem rank_limit (e : RankedFour A) : Limit A := by
  obtain ⟨t,a,r⟩ := e
  intro n b f g z w
  have h (i : Fin n) : ∀ j, t (f j)≤t (f i) :=
    w (fun j => t (f j)≤t (f i)) ⟨i,Nat.le_refl _⟩
      (fun x y u m => Nat.le_trans (a _ _ (z _) (z _) m) u)
  let i : Fin n := ⟨0,b⟩
  apply small_fin
  exact Scops.inherits (r (t (f i))) g fun j _ => ⟨z _,Nat.le_antisymm (h i j) (h j i)⟩

theorem arbitrary_fours (p : FlareCut.Balanced A) (h : Fills A M) (r : RankedFour A) :
    2^d+live A ≤ A.length+M.length := filled p h (old_graph p (rank_limit r))

end Ternary.Creeper
