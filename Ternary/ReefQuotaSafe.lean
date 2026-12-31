import Ternary.ReefLabelsValid

/-! Using the finite color range in the disjointness criterion. -/
namespace Ternary.ReefQuota
open Cycle Lift
set_option maxHeartbeats 9880000
set_option maxRecDepth 9886

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
open ReefLabels (plan)
theorem enough (M : Nat) : M<2^M := by
  induction M with
  | zero => decide
  | succ M ih => rw [Nat.pow_succ]; omega

theorem safe (L : Coloring X M) : Queenbird.safe (plan L) M := by
  intro x y z u v e _
  obtain ⟨a,b,t⟩ := e
  change L.color x+2^M*a=L.color y+2^M*b at t
  have h := BraidSplit.split (Nat.lt_trans (L.limit x) (enough M))
    (Nat.lt_trans (L.limit y) (enough M)) t
  exact L.separates _ _ _ u v h.1

def group (L : Coloring X M) (i : Nat) := part (plan L).keys (plan L).fst i

theorem mono (L : Coloring X M) (i : Nat) :
    Stripehead.monochrome (plan L) M (group L i) := by
  intro x u y v
  have e := (Rubythroat.part_mem u).2.trans (Rubythroat.part_mem v).2.symm
  exact ⟨⟨0,0,by rw [e]⟩,Harlequin.reflex _ _⟩

end Ternary.ReefQuota
