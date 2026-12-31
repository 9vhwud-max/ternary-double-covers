import Ternary.MaskFaceWatch

/-! A first-bit drop pays for an entire half cube. -/
namespace Ternary.MaskFace
open Cycle Lift
set_option maxHeartbeats 8780000
set_option maxRecDepth 8786

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
theorem base : grow false (bot (d:=d))=bot := (restore (bot (d:=d+1)))

theorem raise : put (bot (d:=d+1)) 0 true=grow true bot := by
  funext i
  cases i using Fin.cases with
  | zero => simp [put,grow]
  | succ j => simp [put,grow,bot,Fin.succ_ne_zero]

theorem crossing {h r : Bits (d+1) → Nat} (p : Rule h) (q : Watch h r)
    (a : h (grow true bot)<h (grow false bot)) :
    h bot=1 ∧ 2^d≤area (fun x => h (grow false x)) ∧ area (fun x => r (grow false x))=0 := by
  rw [base,←raise] at a
  have k := p.cap bot
  have b : h bot≠2 := fun e => by have := p.lock bot 0 rfl e; omega
  have l : h bot=1 := by omega
  have m : h (put bot 0 true)=0 := by omega
  have v (x : Bits d) : 1≤h (grow false x) :=
    p.drop _ _ 0 rfl (start _ _) (compare _) l m
  have z : (fun x : Bits d => r (grow false x))=(fun _ => 0) :=
    funext fun x => q.shut _ _ rfl l m _ (start _ _)
  have c := Marshjay.mono _ _ v
  rw [Marshjay.const,Nat.mul_one] at c
  exact ⟨l,c,by rw [z,Marshjay.const,Nat.mul_zero]⟩

end Ternary.MaskFace
