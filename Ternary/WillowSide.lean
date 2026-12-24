import Ternary.WillowBudget

/-! The centre fails by parity; the sibling label costs at least 84. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t b c : I} {v w : Letter}

theorem two_clear (h : Double L) (ne : v ≠ w)
    (a : Violet.Minimum L t v) (b : Violet.Minimum L t w) : Xi L t = 0 := by
  have p (z : Letter) (r : Violet.Minimum L t z) : C (restrictList L t z) 0 = 0 :=
    (minimum_ranks (restrict_double h t z) r).1
  have e : Xi L t ≤ C (restrictList L t v) 0 + C (restrictList L t w) 0 := by
    simp only [Xi,C,restrict_total,← total_plus]
    apply total_le; intro x _
    have q := pairs_shrink x t
    have r := (letter_mass ne (axis x t)).1
    have z := bitTwo x t
    unfold bit at z
    split <;> split <;> simp <;> omega
  rw [p v a,p w b] at e
  omega

theorem two_center (h : Double L) (ne : v ≠ w) (st : s ≠ t)
    (a : Violet.Minimum L t v) (b : Violet.Minimum L t w)
    (p : ∀ u, Place L s u t .hub) : False := by
  have g (z : Letter) : Y L s t z = 3 := by
    cases p z with
    | hub q => exact y_center q
  have r := Y_sum L s t st
  rw [sum3,g,g,g,two_clear h ne a b] at r
  omega

def term (t b : I) (x : Box 6) := bit x t + bit x t*(1-bit x b)
def lost (s b : I) (x : Box 6) := (1-bit x s)*bit x b

theorem side_columns {u : Letter} (d : Place L s u t (.side b c)) :
    cutFee L s u (term t b)=26 ∧ cutFee L s u (lost t b)=0 := by
  cases d with
  | side f =>
    exact ⟨f.cost (fun t b _ _ _ => t+t*(1-b)),f.cost (fun t b _ _ _ => (1-t)*b)⟩

theorem side_price (L : List (Box 6)) (s t b : I) (ne : v ≠ w) :
    2*depth L t ≤ 2*L.length + total L (fun x => (1+bit x s)*term t b x) +
      (cutFee L t v (lost s b)+cutFee L t w (lost s b)) := by
  simp only [depth_eq,cutFee,← total_const,← total_scale,← total_plus]
  apply total_le; intro x _
  have r : bit x t ≤ (axis x t).hit v + (axis x t).hit w := (letter_mass ne _).1
  simp only [← Nat.add_mul,term,lost]
  rcases bitTwo x t with e|e <;> rcases bitTwo x s with a|a <;>
    rcases bitTwo x b with d|d <;> simp [e,a,d] at r ⊢ <;> omega

theorem joint_side (h : Double L) (ne : v ≠ w)
    (p : ∀ u, Place L s u t (.side b c))
    (x : Place L t v s (.side b c)) (y : Place L t w s (.side b c)) :
    84 ≤ L.length := by
  have a := side_price L s t b ne
  rw [cut_full (fun u => (side_columns (p u)).1),(side_columns x).2,(side_columns y).2] at a
  have := (depth_min h t).1
  omega

end Ternary.Willow
