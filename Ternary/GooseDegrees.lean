import Ternary.GooseBill

/-! Uniqueness of the weight-three edge and the possible degrees. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Sparse.only_three (r : Sparse L) (p : Xij L s t=3) (q : Xij L i j=3) :
    (s=i ∧ t=j) ∨ (s=j ∧ t=i) := by
  obtain ⟨z,F,h⟩ := Birch.charge r.cov r.point r.lines
  have n : s≠t := by intro e; simp [Xij,e] at p
  have u := (exact_bill r h n).1
  rcases (pair_info r h s t).1 p with p|p <;>
    rcases (pair_info r h i j).1 q with q|q <;>
    have := one_spill u p q <;> grind -lia

theorem Sparse.only_four (r : Sparse L) (p : Xij L s t=4) (q : Xij L s j=4) :
    t=j := by
  obtain ⟨z,F,h⟩ := Birch.charge r.cov r.point r.lines
  have := (pair_info r h s t).2 p
  have := (pair_info r h s j).2 q
  grind -lia

theorem Sparse.range (r : Sparse L) (i j : I) :
    Xij L i j=0 ∨ Xij L i j=3 ∨ Xij L i j=4 :=
  dichotomy r.cov r.point r.lines r.edges i j

theorem Sparse.degree (r : Sparse L) (i : I) :
    nPair L i 2=0 ∨ nPair L i 2=3 ∨ nPair L i 2=4 ∨ nPair L i 2=7 := by
  rw [two_deg,Zinc.deg]
  let f (v : Nat) (k : I) := if Xij L i k=v then v else 0
  have a : Xij L i=fun k => f 3 k+f 4 k := by
    funext k
    rcases r.range i k with n|n|n <;> simp [f,n]
  rw [a,sumI_add]
  have w (v : Nat) (p : ∀ j k, Xij L i j=v → Xij L i k=v → j=k) :
      sumI (f v)=0 ∨ sumI (f v)=v := by
    by_cases y : ∃ j, Xij L i j=v
    · obtain ⟨j,e⟩ := y
      have h : f v=fun t => v*(if t=j then 1 else 0) := by
        funext t; by_cases z : t=j
        · simp [f,z,e]
        have b : Xij L i t≠v := fun q => z (p t j q e)
        simp [f,b,z]
      right
      rw [h,sumI_mul,sumI_delta,Nat.mul_one]
    have z (k : I) : Xij L i k≠v := fun q => y ⟨k,q⟩
    simp [f,z,sumI_zero]
  have := w 3 (by intro j k u v; have := r.only_three u v; grind -lia)
  have := w 4 (by intro j k u v; exact r.only_four u v)
  omega

end Ternary.Goose
