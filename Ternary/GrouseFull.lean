import Ternary.GrousePrices

/-! Exclusion of all full directions at order 78. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- The joint payment counts every paired rank-three box against
the common s budget instead of the column of i. -/
theorem joint_pay (v : Skips L s i) :
    loadAt L s 0 i+loadAt L s 1 i+loadAt L s 2 i+nPair L s 3+2*L.length ≤
      depth L i+depth L s := by
  unfold loadAt
  rw [cut_total,← total_const L 2,depth_eq,depth_eq]
  simp only [nPair,← total_plus]
  apply total_le
  intro x p
  have h := v x p
  rcases flag_alt x s with r|r <;> rcases flag_alt x i with k|k <;>
    simp [Chough.bar,r,k] <;> split <;> omega

theorem last_column (h : Double L) (m : L.length=78) (d : Violet.Full L s)
    (p : 1≤nPair L s 2) (e : nGap L s 2≤8) :
    735+nPair L s 3 ≤ Skylark.W L := by
  obtain ⟨k,r,v⟩ := skip_exists h d p
  have l (u : Letter) := nonmain h (d u) r v e
  have := l 0; have := l 1; have := l 2
  have := joint_pay v
  have := (parallel_width h d).1
  have := (range_at h m d k).2.1
  omega

/-- No assumption about how the role of a coordinate changes
between the three planes. -/
theorem no_full (h : Double L) (m : L.length=78) : ¬Violet.Full L s := by
  intro d
  obtain ⟨_,p,q,e,y⟩ := narrow h m d
  have := last_column h m d p e
  have := (range_at h m d s).2.2
  omega

theorem two (h : Double L) (m : L.length=78) (i : I) : many L i≤2 := by
  obtain ⟨r,e,_⟩ := count_axis L i
  have n : many L i≠3 := fun t => no_full h m (e t)
  omega

theorem at_least (h : Double L) (m : L.length=78) (i : I) : 124≤depth L i := by
  have := count_cost h i
  have := two h m i
  omega

end Ternary.Grouse
