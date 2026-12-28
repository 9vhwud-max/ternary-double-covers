import Ternary.AracariCuts

/-! Volume and lengths in rank coordinates on six axes. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem table6 (A : List (Box 6)) (g : Nat → Nat) :
    total A (fun b => g (pairs b)) = g 0*C A 0+g 1*C A 1+g 2*C A 2+g 3*C A 3+g 4*C A 4+g 5*C A 5+g 6*C A 6 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total A)
  funext b
  have K : pairs b=0 ∨ pairs b=1 ∨ pairs b=2 ∨ pairs b=3 ∨ pairs b=4 ∨ pairs b=5 ∨ pairs b=6 := by have := pairs_le b; omega
  rcases K with e|e|e|e|e|e|e <;> simp [e]

theorem size6 (A : List (Box 6)) :
    A.length=C A 0+C A 1+C A 2+C A 3+C A 4+C A 5+C A 6 := by
  simpa only [total_const,Nat.one_mul] using table6 A (fun _ => 1)

theorem mass6 {A U : List (Box 6)} (h : Mixed A U) :
    C A 0+2*C A 1+4*C A 2+8*C A 3+16*C A 4+32*C A 5+64*C A 6 +
      2*(C U 0+2*C U 1+4*C U 2+8*C U 3+16*C U 4+32*C U 5+64*C U 6)=1458 := by
  have v := massCount h
  rw [table6 A (fun k => 2^k),table6 U (fun k => 2^k)] at v
  simpa only [Nat.pow_zero,Nat.one_mul] using v

end Ternary.Aracari
