import Ternary.KilldeerAlternatives

/-! Looking back from a saturated rear word. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem outside_four (h : Double L) (e : Six s t j a b c)
    (g : count L s t j 3 u v w=6) (l : Letter) :
    4≤cell L s t j u v w (fun x => small a b c x * (1-ht x a l)) := by
  have n := (tight_three h e u v w g).1
  have y := all_sides h e u v w g l
  have z : cell L s t j u v w (fun x => ht x a l * small a b c x) +
      4*cell L s t j u v w (fun x => ht x a l * heavy a b c x) ≤ 18 := by
    obtain ⟨st,sj,sa,_,_,tj,ta,_,_,ja,_⟩ := (show Six s t j a b c from e)
    rw [← view4 h st sj tj sa ta ja u v w l,← cell_scale,← cell_add]
    apply cell_le
    intro x _ _ _ _
    by_cases p : front a b c x=3
    · have b : back s t j x=3 := (back_eq e x).trans p
      have t := (flag3 _ _ _ x p).1
      simp [small,heavy,Kestrel.mark,p,b,t,Nat.mul_comm]
    by_cases q : front a b c x=0
    · have b : back s t j x=0 := (back_eq e x).trans q
      simp [small,heavy,Kestrel.mark,q,b]
    simp [small,heavy,Kestrel.mark,p,q]
  have k : cell L s t j u v w (fun x => ht x a l * small a b c x) +
      cell L s t j u v w (fun x => small a b c x * (1-ht x a l))=6 := by
    refine Eq.trans ?_ n
    rw [← cell_add]
    apply Kestrel.cell_eq
    intro x _ _ _ _
    rcases hit_cases x a l with i|i <;> simp [i,small,rk,back_eq e,front]
  omega

/-- Looking in the reverse direction, a full stripe leaves exactly
six point defects. Four or more miss any chosen transverse letter. -/
theorem stripe_pay (h : Double L) (e : Six s t j a b c)
    (k : Common L s t j a b c l r z) (q : total L (stripe s t j a l)=6)
    (v : Letter) : 4≤cutFee L a l (away s t j v) := by
  have p := flipSix (cycleSix e)
  have g : count L a b c 3 l r z=6 := by
    have d : total L (stripe s t j a l) ≤ count L a b c 3 l r z := by
      unfold Kestrel.count Kestrel.cell
      rw [← heavy_eq p,← heavy_rot s t j]
      apply total_le
      intro x i
      by_cases u : core s t j x=1
      · rcases hit_cases x a l with m|m
        · simp [Kestrel.stripe,m]
        obtain ⟨b₁,c₁⟩ := k x i u m
        have h : heavy s t j x=1 := by
          unfold core at u
          unfold heavy Kestrel.mark at u ⊢
          by_cases a : front s t j x=3 <;> simp [a] at u ⊢
        simp [Kestrel.stripe,m,b₁,c₁,u,h]
      have f : core s t j x=0 := by
        unfold core heavy rk Kestrel.mark at u ⊢
        by_cases a : front s t j x=3 <;> by_cases b : back s t j x=0 <;>
          simp [a,b] at u ⊢
      simp [Kestrel.stripe,f]
    have := (volume3 h p l r z).1
    omega
  have n := outside_four h p g v
  apply Nat.le_trans n
  unfold Kestrel.cell cutFee away small
  rw [← front_rot s t j]
  apply total_le
  intro x _
  rcases hit_cases x b r with y|y <;> rcases hit_cases x c z with w|w <;> simp [y,w] <;> exact Nat.le_refl _

end Ternary.Killdeer
