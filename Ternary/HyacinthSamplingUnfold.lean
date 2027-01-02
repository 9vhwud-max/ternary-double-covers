import Ternary.HyacinthReceiptUnweighted

/-! Restore isolated and unmarked entries with zero weight. -/
namespace Ternary.HyacinthSampling
open Cycle Lift
set_option maxHeartbeats 18420000
set_option maxRecDepth 18426

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
open HyacinthReceipt
theorem unfold_units (A : List (Box n)) (x : Window n) (f : Box n → Nat) :
    total (units A x) f=total A (fun B => seen true x B*f B) := by
  induction A with
  | nil => rfl
  | cons B A ih =>
    unfold units at ih ⊢
    rw [List.filter_cons,total_cons,marked]
    by_cases b : vol x B=1
    · rw [ite_eq_left (decide_eq_true b),ite_eq_left b,total_cons,ih,Nat.one_mul]
    · rw [ite_eq_right (by simpa using b),ite_eq_right b,ih,Nat.zero_mul,Nat.zero_add]

theorem row (g : Box n → Box n → Bool) (A : List (Box n)) (x : Window n) (B : Box n) :
    deg g (units A x) B=(units (A.filter (g B)) x).length := by
  simp only [units,deg,List.filter_filter]
  apply congrArg (fun p => (A.filter p).length)
  funext C
  exact Bool.and_comm _ _

end Ternary.HyacinthSampling
