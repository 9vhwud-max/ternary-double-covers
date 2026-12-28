import Ternary.MockingbirdCross

/-! The two levels of the charge at a shared hole. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem pay_points (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (n : u≠α) (k : weak L s t j u v w=1) :
    33≤2*total L (core s t j)+total L (sparePoint s t j) := by
  obtain ⟨l,y,o⟩ := third_letter u α
  have z : cutFee L s u (rk s t j 0)+cutFee L s l (rk s t j 0)+
      2*cutFee L t v (rk t j s 0) ≤
      2*total L (core s t j)+total L (sparePoint s t j)+
        cutFee L s u (through s t j v)+cutFee L s l (through s t j v) := by
    simp only [cutFee,rk,← back_rot s t j,← total_scale,← total_plus]
    exact total_le _ _ _ (fun _ p => point_weight d f n o.symm y p)
  rw [(J_numbers (d u n)).2.2.2,(J_numbers (d l o.symm)).2.2.2,
    (J_numbers f).2.2.2,six_through h (d u n) k] at z
  have := cross_nine h (d l o.symm) v
  omega

def frontZero (s t j : I) (k : Nat) (x : Box 6) :=
  small s t j x * rk s t j k x

theorem pay_low (h : Double L) (d : Slot L true s t j u)
    (f : Slot L true t j s v) (k : weak L s t j u v w=1) :
    3≤total L (frontZero s t j 1) ∧ 4≤total L (frontZero s t j 2) := by
  have q (m : Nat) (g : m=1 ∨ m=2) :
      count L s t j m u v w ≤ total L (frontZero s t j m) := by
    apply total_le
    intro x p
    rcases hit_cases x s u with a|a
    · simp [a]
    rcases hit_cases x t v with b|b
    · simp [b]
    rcases hit_cases x j w with c|c
    · simp [c]
    by_cases i : back s t j x=m
    · have n : back s t j x=1 ∨ back s t j x=2 := by omega
      obtain ⟨r,o⟩ := (J_shape d p a).2 n
      rw [back_rot s t j] at n
      have y := ((J_shape f p b).2 n).2
      simp [a,b,c,frontZero,small,Kestrel.mark,front,y,r,o]
    simp [rk,Kestrel.mark,i]
  have := q 1 (.inl rfl); have := q 2 (.inr rfl)
  have := alternative h d v w
  omega

end Ternary.Mockingbird
