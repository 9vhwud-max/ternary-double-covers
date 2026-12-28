import Ternary.WoodhenCuts

/-! At the next point-line price not all axes are tight. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

theorem constant_at {f : Fin d → Nat} {a : Nat} (p : ∀ i, a ≤ f i)
    (q : sumI f ≤ a*d) (i : Fin d) : f i=a := by
  have z := sumI_ge (fun j => f j - a) i
  have s : sumI f=sumI (fun j => f j - a) + a*d := by
    rw [show a*d=sumI (fun _ : Fin d => a*1) by rw [sumI_mul,Myrtle.sumOne],← sumI_add]
    congr 1
    funext j
    have := p j
    omega
  have := p i
  omega

variable {S M : List (Box (d+1+1))}

theorem escape (h : Mixed S M) (z : cost S M=10) :
    2*(d+1+1) < C S 1 + 2*C S 2 + 3*C M 1 := by
  apply Nat.lt_of_not_ge
  intro e
  let f := fun i => D S 1 i+D S 2 i+3*D M 1 i
  have p (i) : 2≤f i := by
    have := (cuts h i).1
    unfold f; omega
  have q : sumI f ≤ 2*(d+1+1) := by
    unfold f
    simp only [sumI_add,sumI_mul,degree_sum]
    omega
  have g (i) : D S 1 i+D S 2 i+3*D M 1 i=2 := constant_at p q i
  have empty (i v) : C (restrictList S i v) 1=0 := by
    have r := (cuts h i).2 (by have := g i; omega) v
    have y (k) : D (restrictList S i v) 1 k=0 := by
      have := child_cap S i k v
      have := g (Violet.away i k)
      have := pin (letter h i v) r k
      omega
    have b := degree_sum (restrictList S i v) 1
    rw [show D (restrictList S i v) 1=(fun _ => 0) from funext y,sumI_zero] at b
    omega
  have j := all_axes S 1
  simp only [empty,sum3,Nat.add_zero,sumI_zero,Nat.add_sub_cancel] at j
  have b : 0<C S 1 := by unfold cost at z; omega
  have j' : 0 < (d+1+1-1)*C S 1 := Nat.mul_pos (by omega) b
  rw [Nat.add_sub_cancel] at j'
  omega

end Ternary.Woodhen
