import Ternary.MegapodeStrip

/-! Four witnesses for each missing transverse flag. -/
namespace Ternary.Megapode
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Each rear letter also meets exactly four of the six strips. -/
theorem strip_four (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    cutFee L a l (strip s t j u)=4 := by
  have k :
      sum3 (fun v => cutFee L a l (Tinamou.chosen s t j u v)) =
        cutFee L a l (strip s t j u)+2*cutFee L a l (panel s t j u) := by
    unfold cutFee
    rw [Sora.sum3tot,← total_scale,← total_plus]
    apply Sora.same; intro x _
    have z := congrArg (fun n => ht x a l * n) (row_split s t j u x)
    change ht x a l * _ = ht x a l * (_+2*_) at z
    rw [Nat.mul_add,Nat.mul_left_comm (ht x a l) 2] at z
    simpa only [sum3,Nat.mul_add,ht] using z
  simp only [row_four h d e l,square_four h d e l] at k
  change 4+4+4 = _+2*4 at k
  omega

theorem strip_exists (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    ∃ x∈L, ht x s u=1 ∧ ht x a l=1 ∧ bit x t=0 ∧ bit x j=1 ∧
      bit x a=1 ∧ bit x b=1 ∧ bit x c=1 := by
  apply Classical.byContradiction; intro n
  have z : cutFee L a l (strip s t j u)=0 := by
    apply Sora.vanish; intro x px
    change ht x a l * strip s t j u x=0
    rcases hit_cases x a l with r|r
    · simp [r]
    by_cases y : strip s t j u x=0
    · simp [y]
    obtain ⟨p,q,z,t⟩ := strip_info y
    exact False.elim (n ⟨x,px,p,r,q,z,all_back e t⟩)
  have := strip_four h d e l
  omega

end Ternary.Megapode
