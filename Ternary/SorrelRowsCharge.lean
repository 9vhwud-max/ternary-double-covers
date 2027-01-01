import Ternary.SorrelRowsUnordered

/-! Charging only the two orders of a pair. -/
namespace Ternary.SorrelRows
open Cycle Lift
set_option maxHeartbeats 13780000
set_option maxRecDepth 13786

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}
theorem once (d : L.Nodup) (h : e∈pairs L) :
    tot (pairs L) (pin e)=1 := by
  simpa only [Rat.mul_one] using read d h (fun _ => 1)

theorem charge (d : L.Nodup) (h : e∈pairs L) (f : ι×ι → Rat)
    (p : ∀ z∈pairs L, f z≤a)
    (s : ∀ z∈pairs L, f z≠0 → z=e ∨ z=e.swap) :
    tot (pairs L) f≤2*a := by
  have b := good h
  have w : e≠e.swap := fun k => b.2.2 (congrArg Prod.fst k)
  have r : tot (pairs L) f ≤
      tot (pairs L) (fun z => a*(pin e z+pin e.swap z)) := by
    apply SorrelSum.mono
    intro z g
    by_cases l : z=e
    · simp only [l,pin,ite_true,ite_eq_right w,Rat.add_zero,Rat.mul_one]
      exact p e h
    by_cases k : z=e.swap
    · simp only [k,pin,ite_true,ite_eq_right (Ne.symm w),Rat.zero_add,Rat.mul_one]
      exact p _ (flip h)
    have q : f z=0 := Classical.byContradiction fun t => (s z g t).elim l k
    simp only [q,pin,ite_eq_right l,ite_eq_right k,Rat.add_zero,Rat.mul_zero,Rat.le_refl]
  rw [SorrelSum.scale,SorrelSum.plus,once d h,once d (flip h),
    show a*(1+1)=2*a by grind] at r
  exact r

end Ternary.SorrelRows
