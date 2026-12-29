import Ternary.TinamousTrace

/-! Two-patch stress descent and the transition to the full-test core. -/
namespace Ternary.Tinamous
open Lower Chart
set_option maxHeartbeats 3150000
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
open Bullfinch
variable {e : Nat} {D Q : List (Box e)} {g : Fin e → Fin d}
theorem tree (p : FlareCut.Balanced A) (w : ¬Danger A 2) : Weka.Tree A := by
  induction d with
  | zero =>
    rw [Weka.tree_iff]
    exact ⟨Monal.pure p (fun i => Fin.elim0 i),by rw [Weka.Below];trivial⟩
  | succ d ih =>
    have s : Weka.Below A := by
      rw [Weka.Below]
      exact fun i v => ih (take_even p i v) fun t => w (lift t)
    refine Weka.tree_iff.mpr ⟨?_,s⟩
    apply Classical.byContradiction
    intro z
    obtain ⟨M,r⟩ := stress s p z
    exact w (first r)

theorem upgrade (w : Danger A 2) (v : ¬∃ i, Solo A i ∧ Patch A i 3) : Danger A 3 := by
  obtain ⟨e,D,Q,g,t,b,s⟩ := w
  refine ⟨e,D,Q,g,t,b,?_⟩
  intro i a
  have m := (s i a).1
  exact ⟨m,fun z => v ⟨_,m,z⟩⟩

end Ternary.Tinamous
