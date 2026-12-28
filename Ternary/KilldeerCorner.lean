import Ternary.KilldeerSaving

/-! A rear point reaches one and only one of the two lines through the hole. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- At a minimum hole all twelve points touch exactly one
of its two lines. -/
def through (s t j : I) (v : Letter) (x : Box 6) :=
  ht x t v * rk s t j 0 x

theorem line_twelve (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=1) :
    sum3 (fun z => count L s t j 0 u v z)=12 := by
  have a : sum3 (weak L s t j u v)=1 := by
    have p := one_hole h d
    have z : sum3 (weak L s t j u v)≤1 := by
      simp only [Kestrel.surface,sum3] at p
      rcases three_letters v with rfl|rfl|rfl <;> unfold sum3 <;> omega
    unfold sum3 at z ⊢
    rcases three_letters w with rfl|rfl|rfl <;> omega
  have := (alternative h d v 0).1
  have := (alternative h d v 1).1
  have := (alternative h d v 2).1
  unfold sum3 at a
  simp only [sum3]
  omega

theorem six_through (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=1) :
    cutFee L s u (through s t j v)=6 := by
  have z := line_twelve h d k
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
  omega

theorem no_corner (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=1) {x : Box 6} (p : x∈L) (a : ht x s u=1)
    (b : back s t j x=0) :
    ht x t v+ht x j w≤1 := by
  rcases hit_cases x t v with y|y
  · have := hit_cases x j w; omega
  rcases hit_cases x j w with z|z
  · omega
  have r := term_cell p a y z (rk s t j 0)
  have g := (alternative h d v w).1
  unfold Kestrel.count at g
  have e : rk s t j 0 x=1 := by simp [rk,Kestrel.mark,b]
  omega

theorem back_change (s t j : I) : back s j t=back s t j := by
  funext x; unfold back front; omega

theorem exact_corner (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=1) {x : Box 6} (p : x∈L) (a : ht x s u=1)
    (b : back s t j x=0) :
    ht x t v+ht x j w=1 := by
  have z : cutFee L s u (through s t j v)+cutFee L s u (through s j t w)=
      cutFee L s u (rk s t j 0) := by
    rw [six_through h d k,six_through h d.swap ((weak_flip L s t j u v w).symm.trans k),
      (J_numbers d).2.2.2]
  unfold cutFee through rk at z
  rw [← total_plus,back_change s t j] at z
  have r := Sora.flawless (by
    intro y q
    rcases hit_cases y s u with i|i
    · unfold ht at i; simp [i]
    by_cases e : back s t j y=0
    · have g := no_corner h d k q i e
      unfold ht at i
      simpa [i,e,Kestrel.mark] using g
    simp [Kestrel.mark,e]) z p
  unfold ht at a
  simpa [a,b,Kestrel.mark] using r

end Ternary.Killdeer
