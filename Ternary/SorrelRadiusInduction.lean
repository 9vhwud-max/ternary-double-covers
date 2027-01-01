import Ternary.SorrelSharpRounding

/-! Transporting the integral gap to every larger length. -/
namespace Ternary.SorrelRadius
open Cycle Lift
set_option maxHeartbeats 14730000
set_option maxRecDepth 14736

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelTruncate (avoid)
variable {α ι : Type} {w : Code ι α} {I : List α} {L : List ι}
variable [DecidableEq ι]
theorem round (h : Sep I w L) (d : L.Nodup) (s : 2≤I.length) :
    (L.length:Rat)≤((16:Rat)/9)*bulk^I.length := by
  induction I generalizing L with
  | nil => simp at s
  | cons i I ih =>
    by_cases p : I.length=1
    · have v := SorrelSharp.two h d (by simp [p])
      rw [List.length_cons,p]
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr v) (by decide +kernel)
    have q : 2≤I.length := by simp at s; omega
    rw [List.length_cons,Rat.pow_succ,←Rat.mul_assoc,Rat.mul_comm _ bulk]
    apply SorrelSharp.pay (w:=w) i
    intro t
    exact ih (SorrelTruncate.cut (I:=[]) (J:=I) (i:=i) h t)
      (d.sublist List.filter_sublist) q

end Ternary.SorrelRadius
