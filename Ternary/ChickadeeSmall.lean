import Ternary.ChickadeeRear

/-! Rank-one occurrences and light occurrences in a crossing plane. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem Aligned.small (d : Aligned L s t j) {x : Box 6} (p : x∈L)
    (k : pairs x≤1) :
    pairs x=1 ∧ changeFee s t j x=5 := by
  obtain ⟨a,b,c,f⟩ := d 0
  have := f.sep.mass x
  have r := J_back f x
  have e := (d.form p).1
  have y : back s t j x=1 := by omega
  have a₀ : bit x s=0 := by omega
  have b₀ : bit x t=0 := by omega
  have c₀ : bit x j=0 := by omega
  exact ⟨by omega,by simp [changeFee,toll,y,a₀,b₀,c₀]⟩

theorem small_price (h : Double L) (d : Aligned L s t j) : 15≤saved L s t j := by
  have z : 8*C L 0+5*C L 1 ≤ saved L s t j := by
    simp only [C,saved,← total_scale,← total_plus]
    apply total_le
    intro x p
    by_cases k : pairs x≤1
    · obtain ⟨a,y⟩ := d.small p k
      simp [a,y]
    simp [show pairs x≠0 by omega,show pairs x≠1 by omega]
  have := Hazel.base_price h
  omega

/-- The low two rear ranks alone, including their actual multiplicities. -/
def lightFee (s t j : I) (x : Box 6) :=
  if back s t j x=1 ∨ back s t j x=2 then 6-back s t j x else 0

theorem light_plane (f : Slot L true t j s u) :
    cutFee L t u (lightFee s t j) = 31 := by
  obtain ⟨a,b,c,g⟩ := f
  simp only [cutFee,lightFee,back_rot s t j,J_back g]
  exact g.cost (fun a b c _ _ =>
    if a+b+c=1 ∨ a+b+c=2 then 6-(a+b+c) else 0)

end Ternary.Chickadee
