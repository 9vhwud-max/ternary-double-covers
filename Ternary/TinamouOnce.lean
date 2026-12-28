import Ternary.TinamouAvoid

/-! Three omissions give an exact partition of the twelve points. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem avoids_price (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x y : Box 6} (p : x∈L)
    (q : Spread s t j u v x) (f : y∈L) (g : ht y s u=1)
    (n : back s t j y=0) :
    1 ≤ ht y a (notch x a)+ht y b (notch x b)+ht y c (notch x c) := by
  obtain ⟨l,al⟩ := touches y a
  obtain ⟨r,br⟩ := touches y b
  obtain ⟨z,cz⟩ := touches y c
  have k := avoids h d e p q f g n al br cz
  obtain ⟨ax,bx,cx⟩ := all_back e q.2.2.2
  rw [omitted ax,omitted bx,omitted cx] at k
  by_cases l' : l=notch x a
  · rw [← l']; omega
  by_cases r' : r=notch x b
  · rw [← r']; omega
  by_cases z' : z=notch x c
  · rw [← z']; omega
  simp [l',r',z'] at k

/-- The three omissions partition the twelve point occurrences into fours. -/
theorem once (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x y : Box 6} (p : x∈L)
    (q : Spread s t j u v x) (f : y∈L) (g : ht y s u=1)
    (n : back s t j y=0) :
    ht y a (notch x a)+ht y b (notch x b)+ht y c (notch x c) = 1 := by
  have m : cutFee L s u (rk s t j 0) = cutFee L s u (pointsAt s t j a (notch x a)) +
      cutFee L s u (pointsAt s t j b (notch x b)) +
      cutFee L s u (pointsAt s t j c (notch x c)) := by
    rw [(J_numbers d).2.2.2,four_per_letter h d e,
      four_per_letter h d (rearSix (rearSix e)),four_per_letter h d (rearSix e)]
  unfold cutFee at m
  rw [← total_plus,← total_plus] at m
  have result := Sora.flawless (by
    intro o po
    rcases hit_cases o s u with so|so
    · unfold ht at so; simp [so]
    by_cases no : back s t j o=0
    · have z := avoids_price h d e p q po so no
      unfold ht at so
      simpa only [so,Nat.one_mul,pointsAt,rk,Kestrel.mark,no,ite_true,Nat.mul_one] using z
    simp [pointsAt,rk,Kestrel.mark,no]) m f
  unfold ht at g
  simpa only [g,Nat.one_mul,pointsAt,rk,Kestrel.mark,n,ite_true,Nat.mul_one] using result.symm

end Ternary.Tinamou
