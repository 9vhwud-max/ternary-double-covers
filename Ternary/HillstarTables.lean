import Ternary.HillstarTransfer

/-! Rank decompositions of the two lists, counted with their original weights. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

theorem table1 (A : List (Box 1)) (g : Nat → Nat) :
    total A (fun b => g (pairs b)) = g 0*C A 0+g 1*C A 1 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total A)
  funext b
  have K : pairs b=0 ∨ pairs b=1 := by have := pairs_le b; omega
  rcases K with e|e <;> simp [e]

theorem size1 (A : List (Box 1)) :
    A.length=C A 0+C A 1 := by
  simpa only [total_const,Nat.one_mul] using table1 A (fun _ => 1)

theorem mass1 {A U : List (Box 1)} (h : Mixed A U) :
    C A 0+2*C A 1 +
      2*(C U 0+2*C U 1)=6 := by
  have v := massCount h
  rw [table1 A (fun k => 2^k),table1 U (fun k => 2^k)] at v
  simpa only [Nat.pow_zero,Nat.one_mul] using v

theorem table2 (A : List (Box 2)) (g : Nat → Nat) :
    total A (fun b => g (pairs b)) = g 0*C A 0+g 1*C A 1+g 2*C A 2 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total A)
  funext b
  have K : pairs b=0 ∨ pairs b=1 ∨ pairs b=2 := by have := pairs_le b; omega
  rcases K with e|e|e <;> simp [e]

theorem size2 (A : List (Box 2)) :
    A.length=C A 0+C A 1+C A 2 := by
  simpa only [total_const,Nat.one_mul] using table2 A (fun _ => 1)

theorem mass2 {A U : List (Box 2)} (h : Mixed A U) :
    C A 0+2*C A 1+4*C A 2 +
      2*(C U 0+2*C U 1+4*C U 2)=18 := by
  have v := massCount h
  rw [table2 A (fun k => 2^k),table2 U (fun k => 2^k)] at v
  simpa only [Nat.pow_zero,Nat.one_mul] using v

theorem table3 (A : List (Box 3)) (g : Nat → Nat) :
    total A (fun b => g (pairs b)) = g 0*C A 0+g 1*C A 1+g 2*C A 2+g 3*C A 3 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total A)
  funext b
  have K : pairs b=0 ∨ pairs b=1 ∨ pairs b=2 ∨ pairs b=3 := by have := pairs_le b; omega
  rcases K with e|e|e|e <;> simp [e]

theorem size3 (A : List (Box 3)) :
    A.length=C A 0+C A 1+C A 2+C A 3 := by
  simpa only [total_const,Nat.one_mul] using table3 A (fun _ => 1)

theorem mass3 {A U : List (Box 3)} (h : Mixed A U) :
    C A 0+2*C A 1+4*C A 2+8*C A 3 +
      2*(C U 0+2*C U 1+4*C U 2+8*C U 3)=54 := by
  have v := massCount h
  rw [table3 A (fun k => 2^k),table3 U (fun k => 2^k)] at v
  simpa only [Nat.pow_zero,Nat.one_mul] using v

theorem table4 (A : List (Box 4)) (g : Nat → Nat) :
    total A (fun b => g (pairs b)) = g 0*C A 0+g 1*C A 1+g 2*C A 2+g 3*C A 3+g 4*C A 4 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total A)
  funext b
  have K : pairs b=0 ∨ pairs b=1 ∨ pairs b=2 ∨ pairs b=3 ∨ pairs b=4 := by have := pairs_le b; omega
  rcases K with e|e|e|e|e <;> simp [e]

theorem size4 (A : List (Box 4)) :
    A.length=C A 0+C A 1+C A 2+C A 3+C A 4 := by
  simpa only [total_const,Nat.one_mul] using table4 A (fun _ => 1)

theorem mass4 {A U : List (Box 4)} (h : Mixed A U) :
    C A 0+2*C A 1+4*C A 2+8*C A 3+16*C A 4 +
      2*(C U 0+2*C U 1+4*C U 2+8*C U 3+16*C U 4)=162 := by
  have v := massCount h
  rw [table4 A (fun k => 2^k),table4 U (fun k => 2^k)] at v
  simpa only [Nat.pow_zero,Nat.one_mul] using v

end Ternary.Hillstar
