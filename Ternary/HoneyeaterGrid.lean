import Ternary.HoneyeaterAxis

/-! Raise each J intersection from 54 to 90. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem cut90 (h : Double L) (f : Frame L s u a b c t j) :
    90≤cutPL L s t := by
  obtain ⟨i,j₀,p,q,r⟩ := Sora.other u
  let F (v : Letter) := cutFee L s v (fun x => Palmchat.fee (outsideRank s x) (bit x t))
  have all : cutPL L s t=sum3 F := by
    unfold cutPL F cutFee
    rw [Sora.sum3tot]
    apply Sora.same; intro x _
    change twicePL (pairs x) (bit x s) (bit x t)=sum3 (fun v => ht x s v * _)
    rw [Kestrel.sum_right,hit_sum]
    rfl
  have near : F u=54 := by
    have k (x : Box 6) : outsideRank s x =
        bit x a+bit x b+bit x c+bit x t+bit x j := by
      have := f.sep.mass x
      unfold outsideRank; omega
    simp only [F,cutFee,k]
    exact f.cost (fun a b c t j => Palmchat.fee (a+b+c+t+j) t)
  have : 18≤F i := Palmchat.remaining h i f.sep.2.2.2.1
  have : 18≤F j₀ := Palmchat.remaining h j₀ f.sep.2.2.2.1
  rw [all,Sora.perm3 _ p q r]
  omega

def weave (L : List (Box 6)) (t j a b c : I) :=
  Kookaburra.along L t a b c+Kookaburra.along L j a b c

theorem weave324 (h : Double L) (z : Six s t j a b c) :
    324≤weave L t j a b c := by
  obtain ⟨_,_,_,_,_,_,ta,tb,tc,ja,jb,jc,_⟩ := z
  have := Groundjay.two_axes h ta; have := Groundjay.two_axes h tb
  have := Groundjay.two_axes h tc; have := Groundjay.two_axes h ja
  have := Groundjay.two_axes h jb; have := Groundjay.two_axes h jc
  unfold weave Kookaburra.along
  omega

end Ternary.Honeyeater
