import Ternary.GrouseLetter

/-! The two lower parents can always be compared in a common letter. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- The second coordinate of a paired rank-two box cannot occur
in any paired rank-three box on the same axis. -/
def Skips (L : List (Box 6)) (s i : I) :=
  ∀ y ∈ L, pairs y=3 → bit y s=1 → bit y i=0

theorem skip_exists (h : Double L) (d : Violet.Full L s) (r : 1≤nPair L s 2) :
    ∃ i, s≠i ∧ Skips L s i := by
  obtain ⟨x,p,k,e⟩ := witness r
  obtain ⟨u,z⟩ := touches x s
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (d u)
  have sc := f.sep.2.2.1
  have v := (rails f p z).1 (by omega)
  refine ⟨c,sc,?_⟩
  intro y q n l
  obtain ⟨w,xw,yw⟩ := common_letter e l
  obtain ⟨a',b',c',t',j',g⟩ := frame_of_minimum h (d w)
  rw [centre g p k e xw sc v]
  exact (rails g q yw).2.1 (by omega)

/-- All projected rank-two boxes still containing the designated
pair must be singletons of the parent at s. -/
theorem weak_column (v : Skips L s i) (u : Letter) :
    cutFee L s u (shown s i 2) ≤ nGap L s 2 := by
  apply total_le
  intro x p
  rcases hit_cases x s u with h|h <;> unfold ht at h <;> rw [h]
  · rw [Nat.zero_mul]; exact Nat.zero_le _
  rw [Nat.one_mul]
  have := v x p
  have := Kestrel.bits x s
  unfold shown Chough.gap
  split <;> split <;> omega

end Ternary.Grouse
