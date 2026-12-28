import Ternary.BellbirdPrice

/-! Apply the projection price to every occurrence. -/
namespace Ternary.Bellbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

def atRank (s : I) (F : Nat → Nat) : Weight := fun x => F (outsideRank s x)

theorem price (L : List (Box 6)) (s : I) (α : Letter) :
    2*total L (fun x => base (pairs x))+onTwo L s α (atRank s due)+
    16*atLetter L s α+2*cutFee L s α (atRank s pointLine)+
    16*width L s+16*C L 6+7*C L 0+2*nGap L s 1+8*nGap L s 3+
    8*total L (stray s α) ≤
    64*L.length+onTwo L s α (atRank s fullFee)+
    cutFee L s α (atRank s (fun k => 2^k))+8*total L (bridge s α) := by
  rw [← total_const L 64]
  simp only [onTwo,atLetter,cutFee,width,C,nGap,← total_scale,← total_plus]
  apply total_le; intro x _
  exact small_table x s α

theorem low_bill (h : Double L) :
    108≤total L (fun x => base (pairs x)) := by
  rw [sum6 L base]
  have k : 108≤18*C L 0+14*C L 1+6*C L 2 :=
    Avocet.even_price (by decide) (by decide) h
  simpa [base] using k

theorem by_rank (L : List (Box 6)) (s : I) (u : Letter) (F : Nat → Nat) :
    cutFee L s u (atRank s F) =
      total (restrictList L s u) (fun x => F (pairs x)) := by
  unfold cutFee
  rw [restrict_total]
  apply Sora.same; intro x _
  have e : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  simp only [atRank,outsideRank,e,Nat.add_sub_cancel]

end Ternary.Bellbird
