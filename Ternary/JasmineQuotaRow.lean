import Ternary.JasmineReleaseTail

/-! Define compatible directed tests separately at each anchor. -/
namespace Ternary.JasmineQuota
open Cycle Lift
set_option maxHeartbeats 19060000
set_option maxRecDepth 19066

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
def Rows (D c q : Nat) (g : Box n → Box n → Bool) (A : List (Box n)) : Prop :=
  ∀ B∈A, ∃ v : Bool, ∀ C∈A, g B C=true → Edge v D c q B C

def K (g : Box n → Box n → Bool) (A : List (Box n)) (H : Nat) :=
  sample g A (min H)

def V (g : Box n → Box n → Bool) (A : List (Box n)) (H : Nat) :=
  sample g A (more H)

theorem rise (g : Box n → Box n → Bool) (A : List (Box n)) (H : Nat) :
    K g A (H+1)=K g A H+V g A H := by
  have e : min (H+1)=(fun d : Nat => 1*min H d+1*more H d) := by
    funext d
    unfold more
    split <;> omega
  rw [K,e,additive g A,K,V,Nat.one_mul,Nat.one_mul]

end Ternary.JasmineQuota
