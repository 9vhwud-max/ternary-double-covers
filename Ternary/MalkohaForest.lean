import Ternary.MalkohaTerminal

/-! Close all three budgets simultaneously for the unpatchable pressure graph. -/
namespace Ternary.Malkoha
open Lower Chart
set_option maxHeartbeats 3040000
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
theorem inherit_tree (p : FlareCut.Balanced A)
    (w : Admissible A (Core A 2)) (s : Weka.Below A) : Weka.Result A := by
  by_cases y : ∃ i, Solo A i ∧ Patch A i 2
  · obtain ⟨i,a,b⟩ := y
    cases d with
    | zero => exact Fin.elim0 i
    | succ d => exact light s p a b
  by_cases m : ∃ i, Solo A i
  · obtain ⟨n,f,b,q,t⟩ := terminal p m
    have a : Crane.Standard n := w n b.pos f b.inj
      (fun i => ⟨q i,fun z => y ⟨_,q i,z⟩⟩) t
    exact Monal.paid_block s p b q a
  exact Monal.pure p (fun i a => m ⟨i,a⟩)

theorem tree (p : FlareCut.Balanced A) (w : Admissible A (Core A 2)) :
    Weka.Tree A := by
  induction d with
  | zero =>
    rw [Weka.tree_iff]
    exact ⟨Monal.pure p (fun i => Fin.elim0 i),by rw [Weka.Below];trivial⟩
  | succ d ih =>
    have s : Weka.Below A := by
      rw [Weka.Below]
      exact fun i v => ih (take_even p i v) (kept w)
    exact Weka.tree_iff.mpr ⟨inherit_tree p w s,s⟩

theorem three_budgets (p : FlareCut.Balanced A) (w : Width A (Core A 2) 4) :
    Weka.Result A := (Weka.tree_iff.mp (tree p (through_four w))).1

end Ternary.Malkoha
