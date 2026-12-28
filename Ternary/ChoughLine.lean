import Ternary.ChoughLayer

/-! Each marked direction costs three rank-two incidences. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

theorem cap (L : List (Box 6)) (s : I) (u : Letter) (k : Nat) :
    C (restrictList L s u) k ≤ nGap L s k + nPair L s (k+1) := by
  rw [letter_total]
  unfold nGap nPair
  rw [← total_plus]
  apply total_le
  intro x _
  rcases hit_cases x s u with h|h <;> simp [h]

theorem line_switch (h : Double L) (a : C L 0=0) (b : C L 1=3) (s : I) :
    nPair L s 1=0 ∨ nPair L s 1=3 := by
  have e : nPair L s 1=Xi L s := by
    unfold nPair Xi
    apply congrArg (total L); funext x
    change bar s 1 x = if pairs x=1 then bit x s else 0
    rcases flag_alt x s with h|h <;> simp [bar,h]
  rw [e]
  obtain ⟨j,p,q⟩ := Joint.star h a b
  by_cases w : s=j
  · exact .inr (w.symm ▸ p)
  exact .inl (q s w)

theorem three_edges (h : Double L) (a : C L 0=0) (b : C L 1=3) (g : Ready L s) :
    3≤nPair L s 2 := by
  have odd : 18 ≤ 3*faceSum L s 0 + 2*faceSum L s 1 := by
    have := Hazel.base_price (restrict_double h s 0)
    have := Hazel.base_price (restrict_double h s 1)
    have := Hazel.base_price (restrict_double h s 2)
    unfold faceSum; omega
  have y := halves L s 1
  have z := halves L s 0
  rcases line_switch h a b s with l|l
  · rw [transfer,transfer,show (0:Nat)+1=1 from rfl,show (1:Nat)+1=2 from rfl] at odd; omega
  obtain ⟨v,f⟩ := g
  have k := cap L s v 1
  rw [(listed h f).2.1,show (1:Nat)+1=2 from rfl] at k
  omega

end Ternary.Chough
