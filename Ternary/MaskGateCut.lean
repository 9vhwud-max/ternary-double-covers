import Ternary.MaskGateRule

/-! The charge condition passes to both Boolean faces. -/
namespace Ternary.MaskGate
open Cycle Lift
set_option maxHeartbeats 8770000
set_option maxRecDepth 8776

open Marshjay
open Larkjay (put same)
variable {d : Nat}
theorem cut_rule {h : Bits (d+1) → Nat} (p : Rule h) (b : Bool) :
    Rule (fun x => h (grow b x)) := by
  refine ⟨fun _ => p.cap _,?_,?_⟩
  · intro x i e m
    rw [←split]
    exact p.lock _ _ (by rw [tail,e]) m
  intro x y i e f u m n
  rw [←split] at n
  apply p.drop _ _ i.succ (by rw [tail,e]) (by rw [tail,f]) _ m n
  intro k
  cases k using Fin.cases with
  | zero => simp only [start,imp_self]
  | succ j => simpa only [tail] using u j

end Ternary.MaskGate
