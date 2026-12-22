import Ternary.LimeFreeBase
import Ternary.LimeHalf

namespace Ternary.LimeFree
open Lower Chart CometCore HaloAxis

variable {d : Nat} {A : List (Box (d+1))}

/-- Price the free-axis contribution using the singleton list and one letter. -/
theorem bound (h : Twice A) (i : Fin (d+1)) (v : Fin 3) :
    6*census 1 1 (fun x => bit A (KiteFace.star i x)) ≤ 2^d *
      (total A (flag i)*(total A (flag i)+1) +
        6*((KiteFace.hue A i v).length+KiteCore.amount A i v)) := by
  have p : ∀ t, tally A t % 2 = 0 := fun t => by have := h t;omega
  have a := LimeHalf.density (evenSingles p i)
  rw [length] at a
  have := pure p i v
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 6]
  omega

end Ternary.LimeFree
