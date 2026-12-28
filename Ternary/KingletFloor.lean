import Ternary.KingletSum

/-! The rear omissions and the six cross prices. -/
namespace Ternary.Kinglet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem mask_floor (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Band L s t j α) (e : Six s t j a b c) :
    8≤C L 6 := by
  have r := raised h d e
  have y := widths e L
  have := Grouse.at_least h m s
  have := quiet_depth h (t:=t) (fun z => e.1 (isolated h m p t z).symm)
  have := quiet_depth h (t:=j) (fun z => e.2.1 (isolated h m p j z).symm)
  have w := Curlew.six L h
  change Skylark.W L + 25 ≤ 10*L.length at w
  omega

theorem small_costs (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (e : Six s t j a b c) :
    96≤jSum L t j ∧ 144≤rSum L a b c ∧ 36≤jCut L t+jCut L j ∧
    810≤centreCost L a+centreCost L b+centreCost L c ∧
    324≤stripe L t j a+stripe L t j b+stripe L t j c := by
  obtain ⟨st,sj,sa,sb,sc,_,ta,tb,tc,ja,jb,jc,_⟩ := e
  exact ⟨Nat.add_le_add (Palmchat.quiet h m p st) (Palmchat.quiet h m p sj),
    Nat.add_le_add (Nat.add_le_add (Palmchat.quiet h m p sa)
      (Palmchat.quiet h m p sb)) (Palmchat.quiet h m p sc),
    Nat.add_le_add (full_cut h t) (full_cut h j),
    Nat.add_le_add (Nat.add_le_add (centre_rate h a) (centre_rate h b)) (centre_rate h c),
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (two_axes h ta) (two_axes h ja))
      (Nat.add_le_add (two_axes h tb) (two_axes h jb)))
      (Nat.add_le_add (two_axes h tc) (two_axes h jc))⟩

end Ternary.Kinglet
