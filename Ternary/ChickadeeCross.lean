import Ternary.ChickadeeSmall

/-! Collecting the low-rank receipts once each. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem collect (d : Aligned L s t j) (f : Slot L true t j s u)
    {x : Box 6} (p : x∈L) (e : ht x t u=1) :
    lightFee s t j x ≤ changeFee s t j x := by
  unfold lightFee
  split
  · rename_i n
    obtain ⟨r,l⟩ := (d.form p).2 n
    have g := (J_shape f p e).2
    rw [← back_rot s t j] at g
    simp [changeFee,toll,(g n).2,r,l]
  exact Nat.zero_le _

theorem crossing_price (h : Double L) (d : Aligned L s t j) (r : Ready L t) :
    31≤saved L s t j := by
  obtain ⟨v,g⟩ := r
  have f := (d 0).across h g
  rw [← light_plane f]
  apply total_le
  intro x p
  change ht x t v * _ ≤ _
  rcases hit_cases x t v with e|e
  · rw [e,Nat.zero_mul]; exact Nat.zero_le _
  rw [e,Nat.one_mul]
  exact collect d f p e

theorem front_floor (h : Double L) (d : Aligned L s t j)
    (e : 250≤depth L t+depth L j) :
    1527 ≤ 6*(depth L t+depth L j)+saved L s t j := by
  by_cases r : Ready L t
  · have := crossing_price h d r; omega
  by_cases k : Ready L j
  · have := crossing_price h d.turn k
    rw [saved_swap L s t j]; omega
  have := quiet_depth h r; have := quiet_depth h k
  have := small_price h d
  omega

end Ternary.Chickadee
