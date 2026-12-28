import Ternary.HillstarCuts

/-! Transport separate ordinary and mask prices in arbitrary dimension. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

open Hazel (sumCuts)

theorem mix_lo {A U : List (Box (d+1))} (h : Mixed A U)
    (f g : List (Box d) → Nat) (a : Nat)
    (p : ∀ S M, Mixed S M → a ≤ f S + g M) :
    3*(d+1)*a ≤ sumCuts f A + sumCuts g U := by
  have e : 3*(d+1)*a = sumI (fun _ : Fin (d+1) => (3*a)*1) := by
    rw [sumI_mul,Myrtle.sumOne,Nat.mul_right_comm]
  unfold sumCuts
  rw [e,←sumI_add]
  apply sumI_mono
  intro i
  have := p _ _ (letter h i 0)
  have := p _ _ (letter h i 1)
  have := p _ _ (letter h i 2)
  simp only [sum3]
  omega

theorem mix_hi {A U : List (Box (d+1))} (h : Mixed A U)
    (f g : List (Box d) → Nat) (a : Nat)
    (p : ∀ S M, Mixed S M → f S + g M ≤ a) :
    sumCuts f A + sumCuts g U ≤ 3*(d+1)*a := by
  have e : 3*(d+1)*a = sumI (fun _ : Fin (d+1) => (3*a)*1) := by
    rw [sumI_mul,Myrtle.sumOne,Nat.mul_right_comm]
  unfold sumCuts
  rw [e,←sumI_add]
  apply sumI_mono
  intro i
  have := p _ _ (letter h i 0)
  have := p _ _ (letter h i 1)
  have := p _ _ (letter h i 2)
  simp only [sum3]
  omega

theorem count (A : List (Box (d+1))) (k : Nat) :
    sumCuts (fun B => C B k) A = (d+1-k)*C A k+2*(k+1)*C A (k+1) :=
  all_axes A k

theorem twolayers {A U : List (Box (d+1))} (h : Mixed A U) :
    18*(d+1) ≤ (3*(d+1))*C A 0+(2*d+6)*C A 1 + 8*C A 2 +
      (6*(d+1))*C U 0 + 12*C U 1 := by
  have y := mix_lo h (fun B => 3*C B 0+2*C B 1) (fun B => 6*C B 0) 6
    (fun _ _ h' => triangle h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.add_sub_cancel,
    Nat.sub_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.reduceAdd] at y ⊢
  omega

theorem massCount (h : Mixed S M) :
    total S (fun b => 2^pairs b)+2*total M (fun b => 2^pairs b)=2*3^d := by
  have f (A B : List (Box d)) :
      total (A++B) (fun b => 2^pairs b)=total A (fun b => 2^pairs b)+
        total B (fun b => 2^pairs b) := by simp [total,List.sum_append]
  have e := volume (expand h)
  rw [f,f] at e
  omega

end Ternary.Hillstar
