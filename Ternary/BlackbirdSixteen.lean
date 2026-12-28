import Ternary.BlackbirdDetermine

/-! Exactly sixteen incidences and four occurrences per letter. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


def pointsAt (s t j a : I) (l : Letter) : Weight :=
  fun x => ht x a l * rk s t j 0 x

theorem per_site (h : Double L) (d : Slot L true s t j u) (e : Six s t j a b c)
    (l v w : Letter) :
    cell L s t j u v w (pointsAt s t j a l) + 2*weak L s t j u v w=2 := by
  by_cases n : weak L s t j u v w=0
  · rw [n]
    exact two_points h (off_hole h d n) e l
  have z := (alternative h d v w).1
  have q := slice_le (f:=rk s t j 0) L s t j u v w a l
  change slotSum L s t j u v w a l (rk s t j 0) + 2*weak L s t j u v w=2
  unfold Kestrel.count at z
  omega

theorem inspect_site (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    Kestrel.surface (fun v w => cell L s t j u v w (pointsAt s t j a l))=16 := by
  have g : Kestrel.surface (fun v w => cell L s t j u v w (pointsAt s t j a l)
      + 2*weak L s t j u v w)=18 := by
    simp only [Kestrel.surface,per_site h d e l,sum3]
  have z := one_hole h d
  simp only [Kestrel.surface,sum3] at g z ⊢
  omega

theorem four_per_letter (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    cutFee L s u (pointsAt s t j a l)=4 := by
  have z := inspect_site h d e l
  rw [plane_cell] at z
  have w : 4*cutFee L s u (pointsAt s t j a l)=16 := by
    refine Eq.trans ?_ z
    unfold cutFee
    rw [← total_scale]
    apply Sora.same
    intro x p
    rcases hit_cases x s u with m|m
    · unfold ht at m; simp [m]
    by_cases r : back s t j x=0
    · obtain ⟨k,n⟩ := (J_shape d p m).1 r
      unfold ht at m
      simp only [m,Nat.one_mul,k,n]
      omega
    simp [pointsAt,rk,Kestrel.mark,r]
  omega

end Ternary.Blackbird
