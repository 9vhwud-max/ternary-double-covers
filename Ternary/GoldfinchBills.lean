import Ternary.GoldfinchTable

/-! Summing the two charges over occurrences. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def S (L : List (Box 6)) (s : I) := total L (fun x => bit x s)
def P (L : List (Box 6)) (s t j : I) := total L (front s t j)
def R (L : List (Box 6)) (s t j : I) := total L (back s t j)
def B (s t j : I) (i : Nat) (x : Box 6) :=
  lowFee (bit x s) (front s t j x) (back s t j x) i
def D (s t j : I) (x : Box 6) :=
  jointFee (bit x s) (front s t j x) (back s t j x)
def H (s t j : I) (x : Box 6) :=
  highFee (bit x s) (front s t j x) (back s t j x)
def N (s t j : I) (x : Box 6) :=
  firstFee (front s t j x) (back s t j x)

theorem major (h : Double L) (d : Band L s t j α) (e : Six s t j a b c) :
    2*1458+26*P L s t j+9*S L s+17*R L s t j+
      9*total L (B s t j 1)+11*total L (B s t j 2)+2*total L (D s t j)+
      9*total L (H s t j)+26*C L 6 ≤
    2*L.length+29*(total L pairs+C L 5+4*C L 6)+14*total L (core s t j) := by
  have v : total L (fun x => 2^pairs x)=1458 := volume h
  rw [← v,← total_const L 2]
  simp only [P,S,R,C,← total_scale,← total_plus]
  apply total_le
  intro x p
  have n := (numeric (valid_entry d e p)).1
  unfold Large at n
  rw [combine e] at n
  exact n

theorem minor (d : Band L s t j α) (e : Six s t j a b c) :
    P L s t j+S L s+total L (B s t j 2)+total L (H s t j)+
      total L (B s t j 1)+total L (N s t j) ≤
    2*L.length+C L 5+2*C L 6+2*total L (core s t j) := by
  rw [← total_const L 2]
  simp only [P,S,C,← total_scale,← total_plus]
  apply total_le
  intro x p
  have n := (numeric (valid_entry d e p)).2
  unfold Little at n
  rw [combine e] at n
  exact n

end Ternary.Goldfinch
