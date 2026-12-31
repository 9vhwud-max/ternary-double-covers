import Ternary.MaskAimSteady

/-! Constant one-bit ratios make saturation irreversible. -/
namespace Ternary.MaskAim
open Cycle Lift
set_option maxHeartbeats 8800000
set_option maxRecDepth 8806

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
theorem extinct {f : Bits d → Nat} (p : Mild f)
    {x y : Bits d} (a : Sub x y) (u : f x=0) : f y=0 := by
  let v (n : Nat) : Bits d := fun j => if j.val<n then y j else x j
  have h (n : Nat) (k : n≤d) : f (v n)=0 := by
    induction n with
    | zero =>
      have m : v 0=x := by funext i; simp [v]
      rwa [m]
    | succ n ih =>
      let i : Fin d := ⟨n,k⟩
      have e : v (n+1)=put (v n) i (y i) := by
        funext j
        by_cases j0 : j=i
        · subst j; simp [put,v,i]
        simp only [v,put,ite_eq_right j0]
        have : j.val≠n := fun r => j0 (Fin.ext r)
        split <;> split <;> first | rfl | omega
      rw [e]
      have m : v n i=x i := by simp [v,i]
      have b := ih (by omega)
      by_cases q : y i=v n i
      · rwa [q,same]
      have c : v n i=false := by
        rw [m] at q ⊢
        cases w : x i
        · rfl
        exact False.elim (q ((a i w).trans w.symm))
      have t : y i=true := by
        cases z : y i
        · exact False.elim (q (z.trans c.symm))
        rfl
      obtain ⟨_,_,l⟩ := p i
      rw [t,l _ c,b,Nat.mul_zero]
  have l : v d=y := by funext i; simp [v,i.isLt]
  simpa only [l] using h d (Nat.le_refl d)

theorem steady {f : Bits d → Nat} (p : Mild f) : Steady f := by
  intro x y i a b u
  obtain ⟨c,h,k⟩ := p i
  rw [k _ a,k _ b]
  refine ⟨Nat.mul_le_mul_right _ h,?_⟩
  intro m
  by_cases n : f x=0
  · rw [extinct p u n,Nat.mul_zero,Nat.mul_zero]
  rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero n) m]

end Ternary.MaskAim
