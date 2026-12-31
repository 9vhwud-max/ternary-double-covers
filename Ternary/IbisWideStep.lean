import Ternary.IbisWideWeights

/-! The weight identities for the empty and full regions. -/
namespace Ternary.IbisWide
open Cycle Lift
set_option maxHeartbeats 10860000
set_option maxRecDepth 10866

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
theorem nil (n : Nat) : E (IbisPrice.nil n)=0 ∧ O (IbisPrice.nil n)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [even,odd]
    simp only [IbisSlice.partNil,IbisSlice.traceNil,ih.1,ih.2]
    decide

theorem whole (n : Nat) :
    2*E (full n)=2^n*2^n+2^n ∧ 2*O (full n)+2^n=2^n*2^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [even,odd,Nat.pow_succ]
    simp only [IbisSlice.partFull,IbisSlice.traceFull]
    rw [Nat.mul_mul_mul_comm (2^n) 2 (2^n) 2]
    omega

end Ternary.IbisWide
