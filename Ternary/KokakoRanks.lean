import Ternary.HillstarSlope

/-! Charge every four-dimensional mixed section at its sharp linear rate. -/
namespace Ternary.Kokako
open Lower Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem table5 (A : List (Box 5)) (g : Nat → Nat) :
    total A (fun b => g (pairs b)) = g 0*C A 0+g 1*C A 1+g 2*C A 2+g 3*C A 3+g 4*C A 4+g 5*C A 5 := by
  simp only [C,←total_scale,←total_plus]
  apply congrArg (total A)
  funext b
  have K : pairs b=0 ∨ pairs b=1 ∨ pairs b=2 ∨ pairs b=3 ∨ pairs b=4 ∨ pairs b=5 := by have := pairs_le b; omega
  rcases K with e|e|e|e|e|e <;> simp [e]

theorem size5 (A : List (Box 5)) :
    A.length=C A 0+C A 1+C A 2+C A 3+C A 4+C A 5 := by
  simpa only [total_const,Nat.one_mul] using table5 A (fun _ => 1)

theorem mass5 {A U : List (Box 5)} (h : Mixed A U) :
    C A 0+2*C A 1+4*C A 2+8*C A 3+16*C A 4+32*C A 5 +
      2*(C U 0+2*C U 1+4*C U 2+8*C U 3+16*C U 4+32*C U 5)=486 := by
  have v := massCount h
  rw [table5 A (fun k => 2^k),table5 U (fun k => 2^k)] at v
  simpa only [Nat.pow_zero,Nat.one_mul] using v

theorem slope4 (h : Mixed A U) :
    1920 ≤ 35*C A 0 + 42*C A 1 + 49*C A 2 + 56*C A 3 + 63*C A 4 + 70*C A 5 +
      (40*C U 0 + 48*C U 1 + 56*C U 2 + 64*C U 3 + 72*C U 4 + 80*C U 5) := by
  have x := mix_lo h (fun B => 7*B.length) (fun B => 8*B.length) 128
    (fun _ _ h' => by have := Hillstar.four h'; omega)
  rw [Hazel.cut_mul,Hazel.cut_mul,Darter.weight,Darter.weight] at x
  unfold Wigeon.W at x
  rw [table5 A (fun k => 5+k),table5 U (fun k => 5+k)] at x
  omega

end Ternary.Kokako
