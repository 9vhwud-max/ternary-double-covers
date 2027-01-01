import Ternary.SorrelDoubletonAlphabet

/-! The two-to-one integration rule for arbitrary nonnegative costs. -/
namespace Ternary.SorrelDoubleton
open Cycle Lift
set_option maxHeartbeats 13810000
set_option maxRecDepth 13816

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
variable [DecidableEq ι]
theorem column (h : Sep I w L) (d : L.Nodup) (v : List Slot) (t : 0≤a) :
    tot (pairs L) (fun e => if word I w e=v then a else 0) ≤ 2*a := by
  by_cases m : ∃ e∈pairs L, word I w e=v
  · obtain ⟨e,u,rfl⟩ := m
    refine SorrelRows.charge d u _ (fun _ _ => ?_) (fun z j y => ?_)
    · split; exact Rat.le_refl; exact t
    by_cases p : word I w z=word I w e
    · exact SorrelPairs.unique h u j p.symm
    exact False.elim (y (ite_eq_right p))
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  · exact Rat.mul_nonneg (by decide) t
  exact fun x r => ite_eq_right (fun k => m ⟨x,r,k⟩)

theorem integral (h : Sep I w L) (d : L.Nodup) (F : List Slot → Rat)
    (p : ∀ v, 0≤F v) :
    tot (pairs L) (fun e => F (word I w e)) ≤ 2*tot (words alphabet I.length) F := by
  let W := words alphabet I.length
  let f (e : ι×ι) v := if word I w e=v then F v else 0
  have z (e : ι×ι) : F (word I w e)≤tot W (f e) := by
    apply Rat.le_trans (lower (key I w e) (p (word I w e)))
    apply SorrelSum.mono
    intro x _
    unfold f
    split
    · next k => rw [k]; exact Rat.le_refl
    exact Rat.le_refl
  apply Rat.le_trans (SorrelSum.mono (L:=pairs L) (fun i _ => z i))
  rw [swap,←SorrelSum.scale]
  exact SorrelSum.mono (fun v _ => column h d v (p v))

end Ternary.SorrelDoubleton
