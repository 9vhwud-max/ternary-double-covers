import Ternary.GoldfinchBlank

/-! The empty second cut forces a whole column of even line counts. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- One empty further cut forces the whole column even. -/
theorem even_column (h : Double L) (a₀ : C L 0=0) (k : Xi L t=0)
    (n : t≠j) (l : Letter) (z : Sora.points L t j l w=0) :
    Y L t j l % 2=0 := by
  have r := Myrtle.source_sum L t
  have y : Myrtle.sources L t l=0 := by
    unfold sum3 at r
    rcases three_letters l with rfl|rfl|rfl <;> omega
  obtain ⟨a,b,i,o,p⟩ := Sora.other w
  have m := Myrtle.points_sum L n l
  rw [Sora.perm3 _ i o p,z] at m
  have := Hazel.inner_cap L n l a; have := Hazel.inner_cap L n l b
  have := Sora.cut_mod h n l a
  omega

theorem other_lines (h : Double L) (a₀ : C L 0=0) (k : Xi L t=0)
    (l : Letter) (q : Y L t j l % 2=0) :
    3+Y L t j l≤C (restrictList L t l) 1 := by
  obtain ⟨i,y⟩ := Joint.find_odd _ (Joint.odd_row h a₀ t k l)
  have n : i≠j := by intro g; subst j; omega
  have := Y_ne_one h a₀ t k i l
  have r := Avocet.two_terms (fun i => Y L t i l) n
  have e : Y L t i l+Y L t j l≤C (restrictList L t l) 1 :=
    Nat.le_trans r (Nat.le_of_eq (sumY L t l))
  omega

theorem three_fresh (h : Double L) (a₀ : C L 0=0) (b₀ : C L 1=3)
    (k : Xi L t=0) (n : t≠j) (d : Slot L true j t s w)
    (e : Six j t s a b c) : 3+Xij L t j≤nPair L t 2 := by
  have r (l : Letter) := other_lines h a₀ k l (even_column h a₀ k n l (no_point d e l))
  have x := Y_sum L t j n
  have y := transfer L t 1
  have := halves L t 1
  have := r 0; have := r 1; have := r 2
  unfold sum3 at x
  unfold faceSum at y
  rw [show (1:Nat)+1=2 from rfl] at y
  omega

end Ternary.Goldfinch
