import Ternary.BalanceRarePositive

/-! Separate balanced columns and columns with a pair of rare letters. -/
namespace Ternary.BalanceMixed
open Cycle Lift
set_option maxHeartbeats 8250000
set_option maxRecDepth 8256

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open TagSix (Rare)
open TagSymmetry (Solo Exclusive)
def Duo (W : Atlas d) (i : Fin d) :=
  ∃ a b, a≠b ∧ Rare W i a ∧ Rare W i b

def Regime (W : Atlas d) :=
  ∀ i, Twice (fun s => W s i) ∨ Duo W i

def Sparse (W : Atlas d) (E : Bits d) (e : Colors d) :=
  ∀ i, E i=true → Rare W i (e i)

theorem separate {W : Atlas d} (p : Regime W) :
    ∃ E e r, Outside W E ∧ Valid E e r ∧ Sparse W E e ∧ Sparse W E r := by
  classical
  let E := fun i => decide (Duo W i)
  have c (i : Fin d) : ∃ a b : Hue, E i=true → a≠b ∧ Rare W i a ∧ Rare W i b := by
    by_cases u : Duo W i
    · obtain ⟨x,y,m⟩ := u
      exact ⟨x,y,fun _ => m⟩
    exact ⟨0,0,fun h => (u (of_decide_eq_true h)).elim⟩
  let e := fun i => Classical.choose (c i)
  have q (i : Fin d) : ∃ b, E i=true → e i≠b ∧ Rare W i (e i) ∧ Rare W i b :=
    Classical.choose_spec (c i)
  let r := fun i => Classical.choose (q i)
  have f (i : Fin d) : E i=true → e i≠r i ∧ Rare W i (e i) ∧ Rare W i (r i) :=
    Classical.choose_spec (q i)
  refine ⟨E,e,r,?_,fun i h => (f i h).1,fun i h => (f i h).2.1,fun i h => (f i h).2.2⟩
  intro i h
  exact (p i).resolve_right (of_decide_eq_false h)

end Ternary.BalanceMixed
