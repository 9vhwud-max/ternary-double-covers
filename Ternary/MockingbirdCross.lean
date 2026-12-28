import Ternary.MockingbirdReserve

/-! An incidence surcharge for the point parents meeting a transverse minimum. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A letter row in a minimum plane has at most nine point
parents, since each of them covers two cells. -/
theorem cross_nine (h : Double L) (d : Slot L true s t j u) (v : Letter) :
    cutFee L s u (through s t j v)≤9 := by
  have y : sum3 (fun z => count L s t j 0 u v z)=
      2*cutFee L s u (through s t j v) := by
    unfold Kestrel.count Kestrel.cell cutFee
    rw [Sora.sum3tot,← total_scale]
    apply Sora.same
    intro x p
    simp only [Kestrel.sum_mul,Kestrel.sum_right,hit_sum,through]
    rcases hit_cases x s u with m|m
    · unfold ht at m; simp [ht,m]
    by_cases r : back s t j x=0
    · have q := ((J_shape d p m).1 r).2
      simp [ht,q,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    simp [rk,Kestrel.mark,r]
  have z (w : Letter) : count L s t j 0 u v w≤6 := by
    have := (alternative h d v w).1
    omega
  have bound : sum3 (fun w => count L s t j 0 u v w)≤18 :=
    sum_bound (g:=fun _ => 6) z
  omega

def sparePoint (s t j : I) (x : Box 6) :=
  Kestrel.mark (front s t j x) 2 * rk s t j 0 x

theorem point_weight (d : Band L s t j α) (f : Slot L true t j s v)
    (n : u≠α) (o : l≠α) (y : u≠l) {x : Box 6} (p : x∈L) :
    ht x s u*rk s t j 0 x+ht x s l*rk s t j 0 x+2*(ht x t v*rk s t j 0 x) ≤
      2*core s t j x+sparePoint s t j x+
        ht x s u*through s t j v x+ht x s l*through s t j v x := by
  by_cases b : back s t j x=0
  · rcases hit_cases x t v with a|a
    · have h := (split_hits x s y).1
      have z : ht x s u+ht x s l=0 ∨ front s t j x=bit x s+2 := by
        rcases hit_cases x s u with i|i
        · rcases hit_cases x s l with j₀|j₀
          · left; omega
          have := (J_shape (d l o) p j₀).1 b
          right; unfold front; omega
        have := (J_shape (d u n) p i).1 b
        right; unfold front; omega
      have := bits x s
      simp [through,a,core,heavy,sparePoint,rk,Kestrel.mark,b]
      split <;> split <;> omega
    have q := transverse_all d f p a b
    simp [a,q,through,rk,Kestrel.mark,b]
    omega
  simp [rk,Kestrel.mark,b]

end Ternary.Mockingbird
