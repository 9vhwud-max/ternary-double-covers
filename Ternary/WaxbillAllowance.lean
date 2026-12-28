import Ternary.WaxbillFive

/-! An upper budget on every individual section. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem allowance {d : Nat} {S M : List (Box (d+1))} (h : Mixed S M)
    (f g : List (Box d) → Nat) (k b : Nat)
    (p : ∀ A U, Mixed A U → k ≤ f A + g U)
    (q : Hazel.sumCuts f S + Hazel.sumCuts g M ≤ 3*(d+1)*k+b)
    (i : Fin (d+1)) (v : Fin 3) :
    f (restrictList S i v) + g (restrictList M i v) ≤ k+b := by
  let F := fun j => sum3 (fun w => f (restrictList S j w)) +
    sum3 (fun w => g (restrictList M j w))
  have z (j) : 3*k ≤ F j := by
    have := p _ _ (letter h j 0)
    have := p _ _ (letter h j 1)
    have := p _ _ (letter h j 2)
    simp only [F,sum3]; omega
  have sx : sumI F=sumI (fun j => F j - 3*k) + 3*k*(d+1) := by
    rw [show 3*k*(d+1)=sumI (fun _ : Fin (d+1) => (3*k)*1) by rw [sumI_mul,Myrtle.sumOne],←sumI_add]
    congr 1
    funext j
    have := z j
    omega
  have t : sumI F ≤ 3*k*(d+1)+b := by
    unfold F
    rw [sumI_add,Nat.mul_right_comm]
    exact q
  have w : F i ≤ 3*k+b := by
    have := sumI_ge (fun j => F j - 3*k) i
    omega
  have := p _ _ (letter h i 0)
  have := p _ _ (letter h i 1)
  have := p _ _ (letter h i 2)
  simp only [F,sum3] at w
  have r : v=0 ∨ v=1 ∨ v=2 := by revert v; decide
  rcases r with rfl|rfl|rfl <;> omega

def Small (S M : List (Box 4)) : Prop :=
    C S 0+C S 1=0 ∧
    307*C S 0+350*C S 1+352*C S 2+328*C S 3+288*C S 4+
      (540*C M 0+468*C M 1+384*C M 2+432*C M 3) ≤ 6508

theorem cheap (h : Mixed A U) (n : A.length+U.length=33) (s : A.length=11)
    (i : Fin 5) (v : Fin 3) : Small (restrictList A i v) (restrictList U i v) := by
  obtain ⟨p,z⟩ := (level33 h n).2.1 s
  constructor
  · have := Aracari.section_cap A i v 0
    have := Aracari.section_cap A i v 1
    simp only [Nat.reduceAdd] at *
    omega
  apply allowance h (fun B => 307*C B 0+350*C B 1+352*C B 2+328*C B 3+288*C B 4)
    (fun B => 540*C B 0+468*C B 1+384*C B 2+432*C B 3) 6444 64 (fun _ _ h' => lower h') ?_ i v
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
  have a := Kokako.mass5 h
  have b := triangle h
  rw [Kokako.size5 A,Kokako.size5 U] at n
  rw [Kokako.size5 A] at s
  omega

end Ternary.Waxbill
