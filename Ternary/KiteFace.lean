import Ternary.KiteFaceSeven

/-! A one-axis obstruction in terms of actual full-dimensional edges only. -/
namespace Ternary.KiteFace
open Lower Chart DawnMix HaloAxis JadeSlice CometInd
set_option maxHeartbeats 2000000
variable {d : Nat} {A M X Y : List (Box (d+1))} {g : Nat}
variable {i : Fin (d+1)} {r : Fin 3 → Nat}

theorem required (lo : Floor d) (h : Mixed A M) (loss : A.length+M.length+g=2^(d+1))
    (good : Good A M i r) :
    2^d*(4*g + 2*sum3 r + total A (flag i)) + reserve A M i ≤ 2*debt A M i := by
  have q := axisFee lo h i good
  rw [Nat.pow_succ] at loss
  have t := Nat.mul_le_mul_left (2^d)
    (show 4*g + 2*sum3 r + total A (flag i) +
        (total A (flag i)+2*total M (flag i)) ≤ 2*2^d by omega)
  have := account h i
  grind

theorem demand (lo : Floor d) (h : Mixed A M) (loss : A.length+M.length+g=2^(d+1))
    (good : Good A M i r) (p : A.Perm (X++Y)) :
    2^d*(4*g + 2*sum3 r + total A (flag i)) + reserve A M i ≤
      2*2^d*(graph i X+graph i Y) := by
  have a := required lo h loss good
  have b := mono h i p
  rw [Nat.mul_assoc 2]
  omega

theorem density (lo : Floor d) (h : Mixed A M) (loss : A.length+M.length+g=2^(d+1))
    (good : Good A M i r) :
    3*(2^d*(4*g + 2*sum3 r + total A (flag i)) + reserve A M i) ≤
      2*2^d*graph i A := by
  have a := required lo h loss good
  have b := triple h i
  rw [Nat.mul_assoc 2]
  omega

end Ternary.KiteFace
