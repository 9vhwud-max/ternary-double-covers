import Ternary.ChiffchaffAll

/-! A repeated colour reaches every letter, and two full entries reach each outside cell. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y : Letter}

theorem all_first (h : Double L) (d : Band L s t j α) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (u : Letter) :
    1≤cutFee L s u (ink a b l r) := by
  have y := (reserve_alpha h d e l r).2 p
  by_cases n : u=α
  · subst u; omega
  obtain ⟨o,vo,ko⟩ := third_letter α u
  have g (x) (_ : x∈L) (q : ink a b l r x≠0) : bit x s=1 :=
    (full_axes e (ink_data q).2.1).1
  have eq := twice_total g
  rw [Sora.perm3 _ n vo.symm ko,p] at eq
  have := on_mark h (d o vo.symm) e l r
  omega

theorem every_letter (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (u : Letter) :
    1≤cutFee L s u (ink a b l r) ∧ 1≤cutFee L t u (ink a b l r) ∧
    1≤cutFee L j u (ink a b l r) := by
  refine ⟨all_first h d e p u,?_,?_⟩
  · have y := row_pos h m d f e p u
    rw [across_strip] at y
    exact Nat.le_trans y (strip_le _ _ _ _ _ _)
  have y := column_pos h m d f e p u
  rw [across_strip] at y
  exact Nat.le_trans y (strip_le _ _ _ _ _ _)

theorem full_strip (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (vk : v≠k) (y : Letter) :
    2≤cell L s t j α k y (fun x => if pairs x=6 then 1 else 0) := by
  obtain ⟨l,r,p⟩ := first_repeat h m d f e
  obtain ⟨w,z,n,q⟩ := second_repeat h m d f e l r
  rw [← covered h d f e n p q vk y,← cell_add]
  apply cell_le
  intro x _ _ _ _
  by_cases a₀ : ink a b l r x=0
  · by_cases b₀ : ink a b w z x=0
    · simp [a₀,b₀]
    obtain ⟨u₁,u₂,_⟩ := ink_data b₀
    simp [a₀,u₁,u₂]
  obtain ⟨u₁,u₂,u₃,u₄⟩ := ink_data a₀
  have b₀ : ink a b w z x=0 := by
    apply Classical.byContradiction
    intro n'
    obtain ⟨_,_,i,j'⟩ := ink_data n'
    grind
  simp [u₁,u₂,b₀]

end Ternary.Chiffchaff
