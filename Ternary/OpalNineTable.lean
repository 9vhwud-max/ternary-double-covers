import Ternary.MintDual

/-! The nine-box test allows a child of full size, so no change
assumption is required. -/
namespace Ternary.OpalNine
open MintDual
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000

private def test (x y z : Nat) : Bool :=
  if 9 ≤ x+y+z ∧ x+y+z ≤ 16 then
    let f := 18-(x+y+z)
    let b := min ((9-f)/3) (min x (min y z)/2)
    decide (basic f+(basic x+basic y+basic z)+16*b ≤ 274 ∨
      (f=9 ∧ (x=9 ∨ y=9 ∨ z=9)))
  else true

private theorem cert : ∀ x y z : Fin 10, test x.val y.val z.val = true := by decide +kernel

theorem table (x y z f b : Nat)
    (hx : 2*b ≤ x ∧ x ≤ 9) (hy : 2*b ≤ y ∧ y ≤ 9) (hz : 2*b ≤ z ∧ z ≤ 9)
    (d : f+(x+y+z)=18) (l : 2 ≤ f) (u : 3*b+f ≤ 9) :
    basic f+(basic x+basic y+basic z)+16*b ≤ 274 ∨ (f=9 ∧ (x=9 ∨ y=9 ∨ z=9)) := by
  have t : test x y z = true := cert ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  unfold test at t
  rw [ite_eq_left (by omega),show 18-(x+y+z)=f by omega] at t
  simp only [decide_eq_true_eq] at t
  omega

end Ternary.OpalNine
