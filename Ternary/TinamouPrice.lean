import Ternary.TinamouMask

/-! A duplicate rear mask leaves room for no other rear mask. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Occurrences with one fixed rear mask. -/
def Uniform (L : List (Box 6)) (s t j a b c : I) (x : Box 6) (f : Weight) :=
  back s t j x=3 ∧ ∀ y∈L, f y≠0 →
    f y=1 ∧ back s t j y=3 ∧ notch x a=notch y a ∧ notch x b=notch y b ∧
    notch x c=notch y c

theorem mask_price (h : Double L) (e : Six s t j a b c)
    {x : Box 6} {f : Weight} (z : Uniform L s t j a b c x f) (u v w : Letter) :
    Kestrel.count L s t j 3 u v w + 7*cell L s t j u v w f ≤ 16 := by
  rw [← test_mask h e z.1 u v w]
  unfold Kestrel.count
  rw [← cell_scale,← cell_add]
  apply cell_le
  intro y p _ _ _
  obtain ⟨ax,bx,cx⟩ := all_back e z.1
  by_cases n : f y=0
  · rw [n,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    by_cases m : back s t j y=3
    · obtain ⟨ay,by',cy⟩ := all_back e m
      simp only [rk,Kestrel.mark,m,ite_true]
      exact show 1* (1*1) ≤ _ from Nat.mul_le_mul (meet_pos ax ay)
        (Nat.mul_le_mul (meet_pos bx by') (meet_pos cx cy))
    simp [rk,Kestrel.mark,m]
  obtain ⟨fy,m,la,rb,zc⟩ := z.2 y p n
  obtain ⟨ay,by',cy⟩ := all_back e m
  rw [meet_two ax ay la,meet_two bx by' rb,meet_two cx cy zc,fy]
  simp [rk,Kestrel.mark,m]

theorem mask_cap (h : Double L) (d : Slot L true s t j u) (e : Six s t j a b c)
    {x : Box 6} {f : Weight} (z : Uniform L s t j a b c x f) (v w : Letter) :
    cell L s t j u v w f ≤ 1 := by
  have := mask_price h e z u v w
  have := high_count h d e v w
  have := (alternative h d v w).1
  omega

end Ternary.Tinamou
