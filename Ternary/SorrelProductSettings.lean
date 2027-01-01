import Ternary.SorrelProductFactors

/-! A product of finite sums as a single finite sum. -/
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
def words (U : List β) : Nat → List (List β)
  | 0 => [[]]
  | k+1 => U.flatMap fun t => (words U k).map (t::·)

theorem total0 (U : List β) (f : List β → Rat) :
    tot (words U 0) f=f [] := by
  rw [words,SorrelSum.cons,SorrelSum.empty,Rat.add_zero]

theorem totalS (U : List β) (n : Nat) (f : List β → Rat) :
    tot (words U (n+1)) f=
      tot U (fun t => tot (words U n) (fun l => f (t::l))) := by
  simp only [words,SorrelExchange.flat,SorrelExchange.reindex]

theorem cardinal (U : List β) (n : Nat) :
    (words U n).length=U.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Rat.natCast_inj.mp
    have h := totalS U n (fun _ => 1)
    simp only [SorrelSum.constant,Rat.mul_one,ih] at h
    rw [h,Nat.pow_succ,Rat.natCast_mul,Rat.mul_comm]

def across (f : α → β → Rat) : List α → List β → Rat
  | i::I,t::D => f i t * across f I D
  | _,_ => 1

theorem expand (I : List α) (U : List β) (f : α → β → Rat) :
    tot (words U I.length) (across f I) =
      prodQ I (fun i => tot U (f i)) := by
  induction I with
  | nil => exact total0 U (across f [])
  | cons i I ih =>
    simp only [List.length_cons,totalS,across,SorrelSum.scale (words U I.length),ih,
      SorrelSum.right U,cons]

end Ternary.SorrelProduct
