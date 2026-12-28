import Ternary.PalmchatLift

/-! Exclude two centre changes by prices on individual letters. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem quiet (h : Double L) (m : L.length=78) (p : 2≤many L s) (l : s≠i) :
    48≤Goldfinch.S L i :=
  quiet_pairs h m (fun r => l (isolated h m p i r).symm)

/-- If both A positions agree, the centre cannot trade places with a J. -/
theorem move_centre (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (f : Frame L s u a b c t j) (g : Frame L s v a b j t c) (n : u≠v) : False := by
  obtain ⟨α,ua,va⟩ := third_letter u v
  have y :
      4*(Goldfinch.S L j+Goldfinch.S L c+
        Violet.row L s u a b c t j commonA+
        Violet.row L s v a b j t c commonA)+
      cutFee L s α (fun x => fee (outsideRank s x) (bit x a))+
      total L (fun x => fee (pairs x) (bit x b))≤8*L.length := by
    rw [← total_const L 8]
    simp only [Goldfinch.S,Violet.row,cutFee,← total_scale,← total_plus]
    apply total_le; intro x px
    have b₀ := (check_row f px ua va n).1 (accepts g px)
    have z := row_rank f.sep x ua va n
    have w : outsideRank s x=rank (bit x a) (bit x b) (bit x c) (bit x t) (bit x j) := by
      have := hits3 x s ua va n
      unfold outsideRank
      omega
    rw [w,z]
    exact b₀
  have e₀ : Violet.row L s u a b c t j commonA=26 := f.cost commonA
  have e₁ : Violet.row L s v a b j t c commonA=26 := g.cost commonA
  have := quiet h m p f.sep.2.2.1
  have := quiet h m p f.sep.2.2.2.2.1
  have := full_cut h b
  have := remaining h α f.sep.1
  omega

/-- A shared pair changing from J to A cannot have two different centres. -/
theorem move_pair (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (f : Frame L s u a b c t j) (g : Frame L s v c j t a b) (n : u≠v) : False := by
  obtain ⟨α,ua,va⟩ := third_letter u v
  have y : Goldfinch.S L a+Violet.row L s u a b c t j leftJ+
      Violet.row L s v c j t a b rightA≤1*L.length := by
    rw [← total_const L 1]
    simp only [Goldfinch.S,Violet.row,← total_plus]
    apply total_le; intro x px
    exact (check_row f px ua va n).2 (accepts g px)
  have e₀ : Violet.row L s u a b c t j leftJ=15 := f.cost leftJ
  have e₁ : Violet.row L s v c j t a b rightA=17 := g.cost rightA
  have := quiet h m p f.sep.1
  omega

end Ternary.Palmchat
