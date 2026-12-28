import Ternary.TowheeDuo

/-! Each repeated colour demands a row with two occurrences. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem duo_row (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (n : l≠w ∨ r≠z) (u k : Letter) :
    strip L s t u k (ink a b l r)+strip L s t u k (ink a b w z)≤3 := by
  have q := sum_bound (g:=fun _ => 2) (duo h d f e n u k)
  have g (l r : Letter) (x) (_ : x∈L) (p : ink a b l r x≠0) : bit x j=1 :=
    (full_axes e (ink_data p).2.1).2.2.1
  rw [Kestrel.sum_plus,twice_strip (g _ _),twice_strip (g _ _)] at q
  simp only [sum3] at q
  omega

def used (L : List (Box 6)) (a b : I) (l r : Letter) :=
  if total L (ink a b l r)=0 then 0 else 1

def clash (L : List (Box 6)) (s t a b : I) (α k l r : Letter) :=
  if 2≤strip L s t α k (ink a b l r) then 1 else 0

theorem extra (h : Double L) (d : Band L s t j α)
    (e : Six s t j a b c) (l r : Letter) :
    total L (ink a b l r)≤used L a b l r+
      sum3 (fun k => clash L s t a b α k l r) := by
  obtain ⟨p,q⟩ := reserve_alpha h d e l r
  by_cases n : total L (ink a b l r)=2
  · have g (x) (_ : x∈L) (m : ink a b l r x≠0) : bit x t=1 :=
      (full_axes e (ink_data m).2.1).2.1
    have y := twice_cut g s α
    rw [q n] at y
    simp only [sum3] at y
    have pos : used L a b l r=1 := by simp [used,n]
    rw [pos,n]
    simp only [clash,sum3]
    split <;> split <;> split <;> omega
  unfold used; split <;> omega

end Ternary.Towhee
