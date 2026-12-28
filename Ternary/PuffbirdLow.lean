import Ternary.PuffbirdCertificate

/-! Only the two low volumes at the two collisions have to be counted. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem low_form {s t j : I} (x : Box 6) (e : Six s t j a b c) :
    massLow (back s t j x) =
    rk s t j 0 x+2*rk s t j 1 x+4*rk s t j 2 x := by
  have z := back_cap e x
  have n : ∀ r : Fin 4, massLow r=Kestrel.mark r 0+
      2*Kestrel.mark r 1+4*Kestrel.mark r 2 := by
    decide +kernel
  exact n ⟨back s t j x,by omega⟩

theorem low_cell (h : Double L) (e : Six s t j a b c)
    (z : Kestrel.count L s t j 3 u v w=2) :
    cell L s t j u v w (fun x => massLow (back s t j x))=38 := by
  have k : (fun x => massLow (back s t j x))=
      fun x => rk s t j 0 x+2*rk s t j 1 x+4*rk s t j 2 x :=
    funext (fun x => low_form x e)
  rw [k,cell_add,cell_add,cell_scale,cell_scale]
  have a₀ := (volume3 h e u v w).1
  unfold Kestrel.count at a₀ z
  omega

theorem twice_low (x : Box 6) (s t j : I) (α v k o δ ε y : Letter)
    (vk : v≠k) (vo : v≠o) (ko : k≠o)
    (de : δ≠ε) (dy : δ≠y) (ey : ε≠y) (F : Weight) :
    ht x s α*(ht x t k*(ht x j δ*F x))+
      ht x s α*(ht x t o*(ht x j ε*F x)) ≤
    ht x s α*min (rest t v x) (rest j y x)*F x := by
  rw [two_letters t vk.symm vo.symm ko,two_letters j dy ey de]
  rw [← Nat.mul_assoc (ht x t k),← Nat.mul_assoc (ht x t o),← Nat.mul_assoc,← Nat.mul_assoc (ht x s α) (ht x t o * ht x j ε),← Nat.add_mul]
  apply Nat.mul_le_mul_right
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  rcases hit_cases x t k with i|i <;> rcases hit_cases x t o with n|n <;>
    rcases hit_cases x j δ with g|g <;> rcases hit_cases x j ε with q|q <;>
    simp [i,n,g,q] <;> omega

end Ternary.Puffbird
