import Ternary.GoldfinchLimit

/-! In the equality case the three lines are all on rear coordinates. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem no_source (d : Slot L true s t j u)
    (e : Six s t j a b c) : Myrtle.sources L s u=0 := by
  apply Sora.vanish
  intro x p
  change (if pairs x=bit x s then ht x s u else 0)=0
  rcases hit_cases x s u with m|m
  · simp [m]
  have k := (J_shape d p m).1
  have y := combine e x
  unfold front at y
  split
  · have := k (by omega)
    omega
  rfl

theorem source_cap (L : List (Box 6)) (s : I) (u : Letter) :
    Myrtle.sources L s u≤C L 0+Xi L s := by
  unfold Myrtle.sources C Xi
  rw [← total_plus]
  apply total_le
  intro x _
  change (if pairs x=bit x s then ht x s u else 0)≤
    (if pairs x=0 then 1 else 0)+(if pairs x=1 then bit x s else 0)
  have := hit_cases x s u; have := bits x s
  split <;> split <;> split <;> omega

theorem no_line (h : Double L) (a₀ : C L 0=0) (b₀ : C L 1=3)
    (d : Slot L true s t j u) (e : Six s t j a b c) : Xi L s=0 := by
  obtain ⟨k,y,q⟩ := Joint.star h a₀ b₀
  by_cases m : s=k
  · subst k
    obtain ⟨v,w,n,g,o⟩ := Sora.other u
    have z := Myrtle.source_sum L s
    rw [Sora.perm3 _ n g o,no_source d e] at z
    have := source_cap L s v; have := source_cap L s w
    have := (Myrtle.child_cost h s v).2.1
    have := (Myrtle.child_cost h s w).2.1
    omega
  exact q s m

theorem no_point (d : Slot L true s t j u) (e : Six s t j a b c)
    (v : Letter) : Sora.points L t s v u=0 := by
  apply Sora.vanish
  intro x p
  change (if pairs x=bit x t+bit x s then ht x t v * ht x s u else 0)=0
  rcases hit_cases x s u with m|m
  · simp [m]
  have k := (J_shape d p m).1
  have y := combine e x
  unfold front at y
  by_cases b : pairs x=bit x t+bit x s
  · have := k (by omega)
    omega
  simp [b]

end Ternary.Goldfinch
