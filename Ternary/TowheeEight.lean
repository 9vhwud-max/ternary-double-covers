import Ternary.TowheeUnique

/-! Six available colours and at most two repeated occurrences. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem two_tones (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (l : Letter) :
    sum3 (used L a b l)≤2 := by
  obtain ⟨r,p⟩ := absent h d f e l
  have small (r : Letter) : used L a b l r≤1 := by
    unfold used; split <;> decide
  have q : used L a b l r=0 := by simp [used,p]
  have := small 0; have := small 1; have := small 2
  unfold sum3
  rcases three_letters r with rfl|rfl|rfl <;> omega

theorem six_tones (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) :
    Kestrel.surface (used L a b)≤6 :=
  sum_bound (g:=fun _ => 2) (two_tones h d f e)

theorem two_rows (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) :
    Kestrel.cube (clash L s t a b α)≤2 := by
  have q := free_row h f e α
  have := one_row h d f e 0
  have := one_row h d f e 1
  have := one_row h d f e 2
  unfold Kestrel.cube
  simp only [sum3]
  rcases three_letters v with rfl|rfl|rfl <;> omega

theorem cross_sum (F : Letter → Letter → Letter → Nat) :
    sum3 (fun l => sum3 (fun r => sum3 (fun i => F i l r)))=
      Kestrel.cube F := by
  simp only [Kestrel.cube,Kestrel.surface,sum3]
  omega

theorem full_count (h : Double L) (d : Band L s t j α) (e : Six s t j a b c) :
    C L 6≤Kestrel.surface (used L a b)+Kestrel.cube (clash L s t a b α) := by
  have q := sum_bound (fun l => sum_bound (extra h d e l))
  rw [← painted_total L a b]
  simp only [Kestrel.sum_plus] at q
  rw [cross_sum] at q
  exact q

/-- This upper bound does not require a size assumption. -/
theorem eight (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) : C L 6≤8 := by
  have := full_count h d e
  have := six_tones h d f e
  have := two_rows h d f e
  omega

end Ternary.Towhee
