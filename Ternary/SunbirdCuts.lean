import Ternary.SunbirdCap

/-! Every marked plane pays at least 58 on each of its two A axes. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem cut58 (h : Double L) (f : Frame L s u a b c t j) :
    58≤cutPL L s a := by
  obtain ⟨i,j₀,p,q,r⟩ := Sora.other u
  let F (v : Letter) := cutFee L s v (fun x => Palmchat.fee (outsideRank s x) (bit x a))
  have all : cutPL L s a=sum3 F := by
    unfold cutPL F cutFee
    rw [Sora.sum3tot]
    apply Sora.same; intro x _
    change twicePL (pairs x) (bit x s) (bit x a)=sum3 (fun v => ht x s v * _)
    rw [Kestrel.sum_right,hit_sum]
    rfl
  have near : F u=22 := by
    have k (x : Box 6) : outsideRank s x =
        bit x a+bit x b+bit x c+bit x t+bit x j := by
      have := f.sep.mass x
      unfold outsideRank; omega
    simp only [F,cutFee,k]
    exact f.cost (fun a b c t j => Palmchat.fee (a+b+c+t+j) a)
  have : 18≤F i := Palmchat.remaining h i f.sep.1
  have : 18≤F j₀ := Palmchat.remaining h j₀ f.sep.1
  rw [all,Sora.perm3 _ p q r]
  omega

theorem same_centre_cap (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v a b c s j) : tax L s t j a b c ≤37 := by
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have ⟨st,sj,_,_,_,tj,_⟩ := z
  have p : ¬Ready L j := no_triple h m st sj tj ⟨u,f.minimum⟩ ⟨v,g.minimum⟩
  apply cap37 h m z p
  exact Nat.add_le_add (Nat.add_le_add (cut58 h f) (cut58 h g))
    (Nat.add_le_add (cut58 h f.ab) (cut58 h g.ab))

end Ternary.Sunbird
