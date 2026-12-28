import Ternary.MockingbirdAlignment

/-! Omissions and the nonhole reached by a free pair. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The omitted letter on a pair side. -/
def notch (x : Box 6) (i : I) : Letter :=
  match axis x i with
  | .one k | .omitOne k => k

theorem omitted {x : Box 6} (q : bit x i=1) (l : Letter) :
    ht x i l = if l=notch x i then 0 else 1 := by
  unfold bit at q
  unfold ht notch
  cases m : axis x i with
  | one => simp [m,isPair] at q
  | omitOne k => simp [Side.hit]

theorem unique_notch {x : Box 6} (q : bit x i=1) (m : ht x i l=0) :
    notch x i=l := by
  rw [omitted q] at m
  split at m <;> grind

theorem all_back (e : Six s t j a b c) {x : Box 6} (m : back s t j x=3) :
    bit x a=1 ∧ bit x b=1 ∧ bit x c=1 :=
  ⟨(mark_axis e x).2 m,(mark_axis (rearSix (rearSix e)) x).2 m,
    (mark_axis (rearSix e) x).2 m⟩

theorem high_count (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v w : Letter) :
    Kestrel.count L s t j 3 u v w + 2*weak L s t j u v w=6 := by
  obtain ⟨g,p,q⟩ := alternative h d v w
  have := (volume3 h e u v w).1
  omega

theorem free_letter (h : Double L) (d : Slot L true s t j u)
    {x : Box 6} (k : bit x j=1) (v : Letter) :
    ∃ w, ht x j w=1 ∧ weak L s t j u v w=0 := by
  apply Classical.byContradiction
  intro n
  have r (w : Letter) : ht x j w ≤ weak L s t j u v w := by
    rcases hit_cases x j w with q|q
    · omega
    have : weak L s t j u v w≠0 := fun p => n ⟨w,q,p⟩
    omega
  have f := sum_bound r
  rw [hit_sum,k] at f
  have m := one_hole h d
  simp only [Kestrel.surface,sum3] at m f
  rcases three_letters v with rfl|rfl|rfl <;> omega

end Ternary.Tinamou
