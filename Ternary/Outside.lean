import Ternary.JointNine
import Ternary.FiniteCeiling
import Ternary.NineLimit

/-! A linear, nonconstant nine-dimensional price not in Relax.Price. -/
namespace Ternary.Joint
open Lower Chart Chart.Relax
variable {L : List (Box 9)}

theorem plain_lift (h : Double L) :
    2754 ≤ 171*C L 0 + 150*C L 1 + 84*C L 2 + 24*C L 3 := by
  have ax (i : Fin 9) :
      306 ≤ 19*sum3 (fun v => C (restrictList L i v) 0) +
        14*sum3 (fun v => C (restrictList L i v) 1) +
        4*sum3 (fun v => C (restrictList L i v) 2) := by
    have ht (v : Fin 3) := eight_cut (restrict_double h i v)
    have := ht 0
    have := ht 1
    have := ht 2
    simp only [sum3]
    omega
  have hi := sumI_mono ax
  simp only [sumI_add,sumI_mul,all_axes,Nat.reduceAdd] at hi
  rw [show sumI (fun _ : Fin 9 => 306) = 2754 by decide +kernel] at hi
  omega

theorem plain_top (h : Double L) :
    162 ≤ 27*C L 0 + 22*C L 1 + 8*C L 2 := by
  have ax (i : Fin 9) :
      18 ≤ 3*sum3 (fun v => C (restrictList L i v) 0) +
        2*sum3 (fun v => C (restrictList L i v) 1) := by
    have ht (v : Fin 3) := eight_top (restrict_double h i v)
    have := ht 0
    have := ht 1
    have := ht 2
    simp only [sum3]
    omega
  have hi := sumI_mono ax
  simp only [sumI_add,sumI_mul,all_axes,Nat.reduceAdd] at hi
  rw [show sumI (fun _ : Fin 9 => 18) = 162 by decide +kernel] at hi
  omega

def newPrice (k : Nat) :=
  102*(if k=0 then 1 else 0) + 73*(if k=1 then 1 else 0) +
  60*(if k=2 then 1 else 0) + 12*(if k=3 then 1 else 0)

theorem nine_price (h : Double L) :
    1377 ≤ total L (fun x => newPrice (pairs x)) := by
  simp only [newPrice,total_plus,total_scale]
  change 1377 ≤ 102*C L 0 + 73*C L 1 + 60*C L 2 + 12*C L 3
  have h₁ := plain_lift h
  obtain ⟨m,hm⟩ := volume_low h
  by_cases ha : C L 0=0
  · by_cases hb : 11 ≤ C L 1
    · have := joint_nine h ha hb; omega
    have := plain_top h
    omega
  · omega

theorem previous_cost : Step.witness newPrice = 1355 := by decide +kernel

/-- A strict separation at dimension 9, not just asymptotically.
All positive rescalings of the price obey the same obstruction. -/
theorem outside_tower {a b : Nat} (p : Price 9 (fun k => a*newPrice k) b) :
    b ≤ a*1355 := by
  have ht := p.test9
  have he : evalPrice h9 9 newPrice = 2^9*D9*1355 := by decide +kernel
  have mul : evalPrice h9 9 (fun k => a*newPrice k) = a * evalPrice h9 9 newPrice := by
    unfold evalPrice
    rw [← scale]
    apply agree
    intro k r _
    dsimp only
    ac_rfl
  rw [mul,he] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^9*D9 by decide)
  exact Nat.le_trans ht (Nat.le_of_eq (by ac_rfl))

theorem separation_nine :
    (∀ A : List (Box 9), Double A → 1377 ≤ total A (fun x => newPrice (pairs x))) ∧
    ¬ Price 9 newPrice 1377 := by
  refine ⟨fun _ h => nine_price h, ?_⟩
  intro hp
  have hu := outside_tower (a:=1) (b:=1377) (by simpa using hp)
  omega

end Ternary.Joint
