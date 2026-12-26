import Ternary.RazorbillResponse

/-! An outgoing parity test for deleting candidate words. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

def back (D : Base α) (T : α → α → Bool) (y : Mask α) (i : α) :=
  parity D.axes fun j => T i j && y j

def orth (D : Base α) (x y : Mask α) :=
  parity D.axes fun i => x i && y i

variable (D : Base α) (T : α → α → Bool)

theorem adjoint (z y : Mask α) :
    parity D.axes (fun i => y i && flow D T z i) =
    parity D.axes (fun j => z j && back D T y j) := by
  simp only [flow,back,← parity_and]
  rw [commute]
  apply parity_congr
  intro j _
  apply parity_congr
  intro i _
  cases y i <;> cases z j <;> simp

theorem quiet {J z y : Mask α} (sy : sub y J) (sz : sub z J)
    (v : ∀ i, J i = true → back D T y i = (y i && !flow D T J i)) :
    orth D y (response D T J z) = false := by
  let f := fun i => y i && flow D T z i
  let g := fun i => z i && back D T y i
  have e (i : α) : (y i && response D T J z i) = Bool.xor (f i) (g i) := by
    unfold response f g
    cases j : J i
    · have a : y i = false := by
        cases hy : y i
        · rfl
        · exact False.elim (by rw [sy i hy] at j; contradiction)
      have b : z i = false := by
        cases hz : z i
        · rfl
        · exact False.elim (by rw [sz i hz] at j; contradiction)
      simp [a,b]
    · rw [v i j]
      cases y i <;> cases z i <;> simp
  unfold orth
  rw [parity_congr D.axes (fun i _ => e i), parity_xor]
  have a : parity D.axes f = parity D.axes g := adjoint D T z y
  rw [a]; simp

theorem dual {J y : Mask α} (k : keep D T J = true) (sy : sub y J)
    (v : ∀ i, J i = true → back D T y i = (y i && !flow D T J i)) : y = empty α := by
  funext i
  cases e : y i
  · rfl
  · have hx : sub (dot i) J := by
      intro j hj
      have b : j = i := of_decide_eq_true hj
      rw [b]; exact sy i e
    obtain ⟨z,g⟩ := response_onto D T k (dot i)
    have hz := response_sub D T (J := J) (x := z) (by rwa [g])
    have u := quiet D T sy hz v
    rw [g,orth,parity_at D.nd (D.full i),e] at u
    contradiction

end Ternary.Razorbill
