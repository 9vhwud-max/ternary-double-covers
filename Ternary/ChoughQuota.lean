import Ternary.ChoughMoves

/-! The budget for the four remaining widths. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- Rank-five occurrences having both indicated pair sides. -/
def joint (L : List (Box 6)) (s t : I) :=
  total L (fun x => if pairs x=5 ∧ bit x s=1 ∧ bit x t=1 then 1 else 0)

theorem split_five (z : Six s t j a b c) (L : List (Box 6)) :
    nGap L s 5 + nGap L t 5 + joint L s t = C L 5 := by
  unfold nGap joint C
  rw [← total_plus,← total_plus]
  apply congrArg (total L); funext x
  have h := z.mass x
  have := bits x j; have := bits x a; have := bits x b; have := bits x c
  unfold gap
  have := bits x s; have := bits x t
  split <;> split <;> split <;> split <;> omega

theorem joint_price (h : Double L) (z : Six s t j a b c) :
    2*(depth L j+depth L a+depth L b+depth L c + joint L s t)+C L 0+218 ≤
    16*L.length := by
  apply allowance (w₁:=depth L s) (w₂:=depth L t) (g:=C L 6)
    _ (axis_price h s) (axis_price h t) (Nat.le_of_eq (split_five z L))
  have t := (limit h).1
  unfold account at t
  have := widths z L
  omega

theorem activate (h : Double L) (m : L.length=78) (z : Six s t j a b c)
    (large : 12≤joint L s t) :
    Ready L j ∨ Ready L a ∨ Ready L b ∨ Ready L c := by
  by_cases p : Ready L j
  · exact .inl p
  by_cases q : Ready L a
  · exact .inr (.inl q)
  by_cases r : Ready L b
  · exact .inr (.inr (.inl r))
  by_cases w : Ready L c
  · exact .inr (.inr (.inr w))
  have := quiet_depth h p; have := quiet_depth h q
  have := quiet_depth h r; have := quiet_depth h w
  have := joint_price h z; omega

end Ternary.Chough
