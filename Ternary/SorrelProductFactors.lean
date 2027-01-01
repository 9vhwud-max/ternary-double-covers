import Ternary.SorrelAverageQuartic

/-! Products of local multipliers. -/
namespace Ternary.SorrelProduct
open Cycle Lift
set_option maxHeartbeats 13760000
set_option maxRecDepth 13766

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
def prodQ (I : List α) (f : α → Rat) : Rat :=
  (I.map f).foldr (· * ·) 1

theorem nil (f : α → Rat) : prodQ [] f=1 := rfl

theorem cons (i : α) (I : List α) (f : α → Rat) :
    prodQ (i::I) f=f i*prodQ I f := rfl

theorem same {f g : α → Rat} (h : ∀ i∈I, f i=g i) :
    prodQ I f=prodQ I g := by
  unfold prodQ
  rw [List.map_congr_left h]

theorem vanish {f : α → Rat} {i : α} (s : i∈I) (h : f i=0) :
    prodQ I f=0 := by
  induction I with
  | nil => cases s
  | cons j I ih =>
    rw [cons]
    rcases List.mem_cons.mp s with rfl|m
    · rw [h,Rat.zero_mul]
    rw [ih m,Rat.mul_zero]

theorem eqConst (I : List α) (a : Rat) : prodQ I (fun _ => a)=a^I.length := by
  induction I with
  | nil => simp [nil]
  | cons i I ih =>
    rw [cons,ih,List.length_cons,Rat.pow_succ,Rat.mul_comm]

theorem pair (I : List α) (f g : α → Rat) :
    prodQ I (fun i => f i*g i)=prodQ I f * prodQ I g := by
  induction I with
  | nil => simp [nil]
  | cons i I ih => rw [cons,cons,cons,ih]; grind

theorem power (I : List α) (f : α → Rat) (n : Nat) :
    prodQ I (fun i => (f i)^n)=(prodQ I f)^n := by
  induction I with
  | nil => simp [nil,oneP]
  | cons i I ih => rw [cons,ih,cons,mulP]

end Ternary.SorrelProduct
