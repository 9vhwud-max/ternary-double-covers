import Ternary.KestrelBinary

/-! A saturated three-cube has four squares on every plane and only point defects. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def heavy (s t j : I) : Weight := fun x => mark (front s t j x) 3
def small (s t j : I) : Weight := fun x => mark (front s t j x) 0

theorem heavy_rot (s t j : I) : heavy s t j = heavy t j s := by
  unfold heavy; rw [front_rot s t j]

theorem heavy_eq (z : Six s t j a b c) : heavy a b c = rk s t j 3 := by
  funext x; unfold heavy rk; rw [back_eq z]; rfl

theorem flag3 (s t j : I) (x : Box 6) (p : front s t j x=3) :
    bit x s=1 ∧ bit x t=1 ∧ bit x j=1 := by
  have := bits x s; have := bits x t; have := bits x j; unfold front at p; omega

theorem cap_four (h : Double L) (z : Six s t j a b c) (u v w i : Letter) :
    cell L s t j u v w (fun x => ht x a i * heavy a b c x) ≤ 4 := by
  obtain ⟨st,sj,sa,_,_,tj,ta,_,_,ja,_⟩ := (show Six s t j a b c from z)
  have y := view4 h st sj tj sa ta ja u v w i
  suffices 4 * cell L s t j u v w (fun x => ht x a i * heavy a b c x) ≤ 18 by omega
  rw [← y,← cell_scale]
  apply cell_le; intro x _ _ _ _
  by_cases p : front a b c x=3
  · have f : back s t j x=3 := (back_eq z x).trans p
    have b1 := (flag3 _ _ _ x p).1
    simp only [heavy,mark,p,f,b1,ite_true,Nat.mul_one]
    omega
  simp [heavy,mark,p]

theorem tight_three (h : Double L) (z : Six s t j a b c) (u v w : Letter)
    (n : count L s t j 3 u v w = 6) :
    count L s t j 0 u v w = 6 ∧ count L s t j 1 u v w = 0 ∧ count L s t j 2 u v w = 0 := by
  obtain ⟨A,g,T⟩ := view3 h z.1 z.2.1 z.2.2.2.2.2.1 u v w
  have M (k) : count L s t j k u v w = C A k := T (fun r => mark r k)
  have y := Thorn.fee3 g
  rw [raw_view] at y
  have z3 : Support.c33 (Wren.view A) = 6 := (M 3).symm.trans n
  have z0 : Support.c30 (Wren.view A) = 6 := by
    have p := (Wren.sizes g).2
    unfold charge3 at y
    have ar (i l r t : Nat) (a : 54 ≤ 9*i+10*l+6*r)
        (b : i+2*l+4*r+8*t=54) (c : t=6) : i=6 := by omega
    exact ar _ _ _ _ y p z3
  have q : count L s t j 0 u v w=6 := (M 0).trans z0
  have := (volume3 h z u v w).1
  omega

theorem all_sides (h : Double L) (z : Six s t j a b c) (u v w : Letter)
    (n : count L s t j 3 u v w = 6) (i : Letter) :
    cell L s t j u v w (fun x => ht x a i * heavy a b c x) = 4 := by
  have r : sum3 (fun k => cell L s t j u v w (fun x => ht x a k * heavy a b c x)) =
      2*count L s t j 3 u v w := by
    unfold count cell
    rw [Sora.sum3tot,← total_scale]
    apply congrArg (total L); funext x
    simp only [sum_mul,sum_right,hit_sum,← heavy_eq z]
    by_cases p : front a b c x=3
    · rw [(flag3 _ _ _ x p).1]
      simp only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm,show 1+1=2 by rfl]
    simp [heavy,mark,p]
  apply sum_eq_cap (g:=fun _ => 4) (cap_four h z u v w)
  rw [r,n]; rfl

theorem vol3_rk (h : Double L) (z : Six s t j a b c) :
    total L (fun x => 2^front s t j x * 2^back s t j x) = 1458 := by
  refine Eq.trans ?_ (volume h)
  apply congrArg (total L); funext x
  have m : front s t j x + back s t j x = pairs x := by
    rw [back_eq z,z.mass]; unfold front; omega
  simp only [← Nat.pow_add,m]

end Ternary.Kestrel
