import Ternary.SereinBalanceCounts

/-! A greedy maximum restricted to an eligible subset. -/
namespace Ternary.SereinCounted
open Cycle Lift
set_option maxHeartbeats 11330000
set_option maxRecDepth 11336

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {r : Nat}
open SereinEntry (Linear Free Iso Orth Frame)
variable {U : G k → V (n+1)} {P : V (n+1) → G n}
open SereinTail (Probe Good)
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
open SereinAverage (adv)
open SereinBalance (gain room)
theorem choose (L : List α) (W : α → Prop) (f : α → Nat) (a b : Nat)
    (h : 0<total L (fun x => bit (W x)))
    (z : a*total L (fun x => bit (W x))≤b*total L (fun x => bit (W x)*f x)) :
    ∃ x, W x ∧ a≤b*f x := by
  by_cases e : ∃ x, W x ∧ a≤b*f x
  · exact e
  have u : total L (fun x => b*(bit (W x)*f x)+bit (W x))≤
      total L (fun x => a*bit (W x)) := by
    apply total_le
    intro x _
    by_cases p : W x
    · rw [yes p,Nat.one_mul,Nat.mul_one]
      exact Nat.lt_of_not_ge fun y => e ⟨x,p,y⟩
    simp [no p]
  rw [total_plus,total_scale,total_scale] at u
  omega

theorem lower (q : Probe P) (g : Good P U) :
    kept P U≤total (columns (n+1))
      (fun v => bit (Allowed U v)*bit (Good P (adv U v))) := by
  apply total_le
  intro v _
  by_cases h : Keep P U v
  · rw [yes h,yes (SereinCount.eligible h),yes (SereinAverage.survive q g h)]
    exact Nat.le_refl _
  rw [no h]
  exact Nat.zero_le _

end Ternary.SereinCounted
